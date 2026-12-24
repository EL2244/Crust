import Sylvanite.Proof.Math.Tokens.Ends
import Sylvanite.Proof.Impl.Tokens.ClientLocal
import Sylvanite.Proof.Math.Tokens.AuthRound
import Sylvanite.Proof.Math.Tokens.JsonRound
/-! Runs of the code that reach Get, Validate, Random, Blind, Post, Finalize and Header. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Cl
open Sylvanite.Tok Sylvanite.Tok.Client

noncomputable def follow (c : accept.Config) (o' : MObj) (l : List Runs.Move) : MObj :=
  l.foldl (fun o' mv => o'.move (cfgV c) (moveOf o'.act mv)) o'

theorem Rel.follow {c o o'} (h : Rel c o o') (r : Runs.Reach c o) (l) : ∃ n, Runs.Reach c n ∧ Rel c n (follow c o' l) := by
  induction l generalizing o o' with
  | nil => exact ⟨o, r, h⟩
  | cons mv l ih => obtain ⟨n, e, h'⟩ := h.move mv; exact ih h' (r.move mv e)

def core (o : MObj) : Next L Bytes Bytes Bytes := (o.mem, o.pos, o.act)

/-- The model after the events, oldest first. -/
noncomputable def ahead (c : accept.Config) (x : Next L Bytes Bytes Bytes) (l : List machine.Event) : Next L Bytes Bytes Bytes :=
  l.foldl (fun x ev => step (cfgV c) x.1 x.2.1 (evOf x.2.2 ev)) x

theorem core_follow (c o) (l : List machine.Event) : core (follow c o (l.map .got)) = ahead c (core o) l := by
  induction l generalizing o with
  | nil => rfl
  | cons ev l ih => exact ih _

/-- `listed` for a text that parses to `d`. -/
noncomputable def parsed (c : Config L) (m : Memory) (p : Plan) (old new : Bytes) (d : Directory) : Next L Bytes Bytes Bytes :=
  match orElse .directory (Dir.shipped d c.window) with
  | .error e => stop m e
  | .ok d =>
    match requestUrl c d.listed.uri with
    | .error e => stop m e
    | .ok url => (m, .dueSwap { p with key := lasting c p d, url }, .swap 0 old new)

/-- The list with the date 100. -/
def dated (d : Directory) : Bytes := be 8 100 ++ d.json

theorem list_of {d : Directory} (h : d.WF) (l : (dated d).length ≤ 65535) (w) {n} (a : n ≤ 100) :
    L.list (dated d) w n = orElse .directory (Dir.shipped d w) := by
  have : d.json.length ≤ 65536 := by simp [dated] at l; omega
  rw [dated, list_dated (by decide) (le_min (by omega) (a.trans (by decide))), readDirectory_json h this]; rfl

theorem step_list (c m p old new) {d : Directory} (h : d.WF) {t : V} (e : vV t = dated d) (l : (dated d).length ≤ 65535)
    (a : p.now ≤ 100) :
    step c m (.list p old new) (evOf .list (.Bytes t)) = parsed c m p old new d := by
  simp only [evOf, eventV, BEvent.plain, step, Event.toBytes, e, if_pos (l.trans (show _ ≤ maxList by decide)), orStop]
  unfold listed parsed
  rw [list_of h l _ a]
  rcases orElse .directory (Dir.shipped d c.window) with _ | k
  · rfl
  dsimp only
  cases requestUrl c k.listed.uri <;> rfl

noncomputable def due (c : Config L) (p : Plan) : Bytes := Rec.encTimes (marked [] c.cells.length p.cell (tick c p.now))

theorem step_due (c m p) {z : V} (ez : vV z = []) :
    step c m (.dueRead p) (evOf (.read 0) (.Bytes z)) = (m, .list p [] (due c p), .list) := by
  simp [evOf, eventV, BEvent.plain, ← vV_eq, ez, step, Event.toTimes, Event.toBytes, orStop, due,
    show Rec.readTimes [] = some [] by decide +kernel]

/-- A first refill, up to the list. -/
theorem ahead_list (c m p) {d : Directory} (h : d.WF) {z t : V} (ez : vV z = []) (e : vV t = dated d) (n : (dated d).length ≤ 65535)
    (a : p.now ≤ 100) (l) : ahead c (m, .dueRead p, .read 0) (.Bytes z :: .Bytes t :: l) = ahead c (parsed (cfgV c) m p [] (due (cfgV c) p) d) l := by
  simp only [ahead, List.foldl, step_due _ _ _ ez, step_list _ _ _ _ _ h e n a]

theorem allows_o : AllowsOrigin [111] [111] := .inr ⟨[111], by decide +kernel, rfl⟩

namespace Wit

def vec {α} (l : List α) (h : l.length ≤ 65535 := by decide) : alloc.vec.Vec α := .from l (by scalar_tac)
def text (b : Bytes) (h : b.length ≤ 65535) : V := vec (b.map fun x => ⟨x⟩) (by simpa using h)

def size (n : ℕ) (h : n < 2 ^ 32 := by decide) : Usize :=
  .ofNatCore n (by rcases System.Platform.numBits_eq with e | e <;> simp [e] <;> omega)

def cfg : accept.Config where
  kind := ⟨0x5303#u16, 1#usize, false, num(digestBytes + 1)#usize, size kinds[0].maxPublicKey, size kinds[0].minRequest,
    size kinds[0].maxRequest, size kinds[0].response⟩
  issuer := vec [105#u8]
  base := vec [98#u8]
  request_url := vec [117#u8]
  key_base := vec []
  origins := none
  cells := vec [⟨vec [111#u8], vec []⟩]
  batch := 1#usize
  window := 10#u64
  period := 10#u64
  failures := 1#usize
  sealed := false

def offer : Tok.Offer := ⟨⟨0x5303, [105], [], [111]⟩, none, none, []⟩

theorem offer_len : offer.text.length ≤ 65535 := by decide +kernel

def nil : machine.Event := .Bytes (vec [])
def yes : machine.Event := .Flag true

def dirM : Directory := ⟨[], [⟨0x5303, List.replicate num(digestBytes + 1) 3, 0, 100⟩]⟩
theorem json_len : (dated dirM).length ≤ 65535 := by decide +kernel
def purse : Bytes := Rec.encWallet (1, [(⟨0x5303, List.replicate 32 7, Sha.hash offer.challenge.enc,
  Sha.hash (List.replicate num(digestBytes + 1) 3), List.replicate num(digestBytes) 9⟩, [], 20)])
theorem purse_len : purse.length ≤ 65535 := by decide +kernel

/-- What a refill (`fill`) is given. -/
def events : List machine.Event :=
  [nil, .Bytes (text _ json_len), yes, nil, nil, nil, yes, nil, yes, .Bytes (vec (List.replicate 32 7#u8)), nil,
    .Reply 200#u16 (text (media 0) (by decide +kernel)) (vec []), .Outputs (vec [Array.repeat num(digestBytes)#usize 9#u8]), nil, yes, nil, yes]
/-- What a visit (`ask`) of a new object is given: the wallet `purse`, and a swap that succeeds. -/
def taking : List machine.Event := [.Bytes (text _ purse_len), yes]
def fill : Runs.Move := .begin 1#u8 (vec [0#u8]).deref (vec []).deref 5#u64
def ask : Runs.Move := .begin 0#u8 (text _ offer_len).deref (vec [111#u8]).deref 15#u64

def code : BAction → ℕ
  | .get .. => 1 | .validate .. => 2 | .random _ => 3 | .blind .. => 4 | .post .. => 5 | .finalize _ => 6
  | .header _ => 7 | _ => 0

theorem offers : L.readOffers (bytesV (text _ offer_len).deref.val) = [offerOf offer] := by
  have : bytesV (text _ offer_len).deref.val = offer.text := by simp [text, vec, bytesV, Function.comp_def]
  rw [this]
  exact congrArg (List.map offerOf) (readOffers_text ⟨by unfold Challenge.WF IsName; decide +kernel, by rintro _ ⟨⟩, .inl rfl⟩ (offer_len.trans (by decide)))

theorem text_val (b h) : bytesV (text b h).val = b := by simp [text, vec, bytesV, Function.comp_def]

theorem asked (m) : start (cfgV cfg) m 0 (bytesV (text _ offer_len).deref.val) (bytesV (vec [111#u8]).deref.val) 15 =
    if m.shown then stop m .empty else
      (({ m with shown := true }, .takeRead (plan (cfgV cfg) 0 0 15), .readW) : Next L Bytes Bytes Bytes) := by
  unfold start
  rw [offers, if_neg (by decide), if_pos rfl, show choose (cfgV cfg) [offerOf offer] (bytesV _) = .ok 0 by
    rw [show bytesV (vec [111#u8]).deref.val = [111] by decide +kernel]
    simp only [choose, first, fits, offerOf, offer, allows_o]
    decide +kernel]

theorem dirM_wf : dirM.WF := ⟨nofun, by decide, by
  rintro _ (_ | ⟨_, ⟨⟩⟩); exact ⟨⟨_, rfl, by decide⟩, by decide, by decide, by decide⟩⟩

noncomputable def x1 : Next L Bytes Bytes Bytes := ({}, .dueRead (plan (cfgV cfg) 1 0 5), .read 0)
noncomputable def x3 := parsed (cfgV cfg) {} (plan (cfgV cfg) 1 0 5) [] (due (cfgV cfg) (plan (cfgV cfg) 1 0 5)) dirM

theorem s1 : core (follow cfg {} [fill]) = x1 := by with_unfolding_all rfl
theorem s3 (l) : ahead cfg x1 (nil :: .Bytes (text _ json_len) :: l) = ahead cfg x3 l :=
  ahead_list _ _ _ dirM_wf rfl (text_val ..) json_len (by decide +kernel) l

theorem follow_cons (c o mv l) : follow c o (mv :: l) = follow c (follow c o [mv]) l := rfl

theorem take_events (n) : events.take (n + 2) = nil :: .Bytes (text _ json_len) :: (events.drop 2).take n := rfl

theorem filling (n) : core (follow cfg {} (fill :: (events.take (n + 2)).map .got)) = ahead cfg x3 ((events.drop 2).take n) := by
  rw [follow_cons, core_follow, s1, take_events, s3]

theorem filled : (List.range 12).map (fun n => code (ahead cfg x3 ((events.drop 2).take n)).2.2.bytes) =
    [0, 0, 1, 2, 0, 0, 0, 3, 4, 5, 6, 0] := by
  delta ahead x3 parsed due cfgV L lib; rw [sha256_eq]; decide +kernel

theorem taken : code (follow cfg {} (ask :: taking.map .got)).act.bytes = 7 := by
  simp only [follow, List.foldl_cons, ask, moveOf, Obj.move]
  erw [asked]
  delta MObj cfgV L lib; rw [sha256_eq]; decide +kernel

theorem cfg_ok : accept.config_ok cfg = .ok true := by
  refine config_ok_complete _ ⟨by decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [cfgV, cfg, cellV, vec, bytesV, kindV]

end Wit

/-- Each of these actions is the last action of some run. -/
theorem reaches (k : ℕ) (h : 1 ≤ k ∧ k ≤ 7) : ∃ c o, Runs.Reach c o ∧ Wit.code (actionV o.act) = k := by
  obtain ⟨m, hm, -⟩ := ok_of memory_spec
  have run (l) := (rel_init Wit.cfg_ok hm).follow (.init Wit.cfg_ok hm) l
  by_cases q : k = 7
  · obtain ⟨o, r, h⟩ := run (Wit.ask :: Wit.taking.map .got)
    exact ⟨_, o, r, h.act ▸ q ▸ Wit.taken⟩
  have : k ∈ (List.range 12).map fun n => Wit.code (ahead Wit.cfg Wit.x3 ((Wit.events.drop 2).take n)).2.2.bytes := by
    rw [Wit.filled]; simp; omega
  obtain ⟨n, -, e⟩ := List.mem_map.1 this
  obtain ⟨o, r, h⟩ := run (Wit.fill :: (Wit.events.take (n + 2)).map .got)
  rw [← Wit.filling] at e
  exact ⟨_, o, r, h.act ▸ e⟩

end Sylvanite.Impl.Tok.Cl
