import MoulinCores.Proof.Engine.KeyedFirst.KeysSends

/-! # First kind on keys: the game above the stack is the game with `relay` on the functionality -/
noncomputable section
namespace MoulinCores.Run.First.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open MoulinCores.Wire.First (Label Lot Twin Tag Named Table With Desk look cover testing)
open SeedEngine.Keyed.Proof
open Frame.Supply (Port Post moves quiet)
open First.Swap (hosting barePorts)
open First.Stack (move isAfter Keeps dress unname hosting_dress collect_named releases_sender anyDraws)
open Run.Swap (lift serve_quiet)
open Run.Stack (Firm Step keysOf derive_eq known_step map_congr_leaves)
open Client (Owned)
attribute [local instance] anyDraws
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (X : F.Rules C C')
  (L : Later K) {B α : Type} {RB : B → Type} (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (w : K.Lots Z)
  (ν : Vec 5 Short → PMF Pair) (N : Counts) (o : p.Party → L.Key) (key : Key)
/-- The host of the run, with the own keys `o` drawn ahead. -/
def ahead : (c : Bytes ⊕ Turn F (K.Post B) ⊕ p.Party) → Home L → Code B RB L (Reply K RB c × Home L)
  | .inl z, s => (·, s) <$> outer (.inr z)
  | .inr (.inr j), s => if s.keys j = none then (fun k => (k ≠ none, { s with keys := update s.keys j (k.map (·, o j)) })) <$> outside L (L.derive j)
    else pure (True, s)
  | .inr (.inl x), s => turn panel L ν N key (.inl x) s
variable {Q : Type} {A : Q → Type} (emb : (c : (F.setting C C').Both) → Prog Q A (Both.Ans _ c)) (pad : (z : Pad p F.Dg) → Prog Q A (z.Val F.rings))
  (ans : (z : L.Key × Pad p F.Dg) → Prog Q A (z.2.Val F.rings))
/-- Ports go down the stack, and `ans` gives values under keys. -/
def below : (c : K.Port B ⊕ L.Key × Pad p F.Dg) → K.Memory Z → Prog Q A (L.Ans RB c × K.Memory Z)
  | .inl c, s => (Run.Stack.bare K X opens Z w c s).via emb
  | .inr z, s => (·, s) <$> ans z
/-- The points from the pieces that a party has read. -/
def stored (u : Full Z) (j : p.Party) (κ : Name) : First.Code F Q A (Held F.rings) := pure (held (fun U => (u.2.1 j κ.1 U).elim 0 (ofKit · κ.2)) j)
/-- A party reads its pieces at its pass, and `pad` gives the values under hidden keys. -/
def wayOn : Way Z Q A := ⟨emb, fun j m => emb (.inl (.peek j m true)), sendOn panel L Z w pad (stored Z), giveOn panel L Z w pad (stored Z)⟩
/-- Under the keys that parties hold, `ans` agrees with `pad`. -/
structure Answers : Prop where
  pair : ∀ s j i z, z.key = .inl s(j, i) → port (ans (keysOf Z w L.toLayer s j i, z)) = asked L Z w pad s j i z
  own : ∀ j d, j ∉ C → ans (o j, .own j d) = pad (.own j d)
/-- The memory of the game on keys, with the named points `nm`. -/
def home (nm : ℕ → Option (ℕ → Named F.rings)) (u : Full Z) : Home L where
  toHome := dress nm (u.1.1.kept + u.1.2.2.kept) u.1.1
  keys j := if j ∈ u.1.2.2.keyed then some (keysOf Z w L.toLayer u.1.2.1 j, o j) else none
  pool := u.2.1
  log := u.2.2
def wipe (s : Home L × K.Memory Z) : Home L × K.Memory Z := ({ s.1 with toHome := unname s.1.toHome }, s.2)
def seen (u : Full Z) : Home L × K.Memory Z := (home L Z w o (fun _ => none) u, u.1.2.1)
structure Sure (u : Full Z) : Prop where
  firm : Firm u.1.2.1
  keyed : ∀ j ∈ u.1.2.2.keyed, 1 < p.N ∧ Run.Stack.Admitted u.1.2.1 j
  owned : Owned C u.1.1.base.toFront
  released : ∀ a j, u.1.1.base.desk.book.releases a j ≠ none → j ∈ u.1.2.2.keyed
/-- The host below the code of the game. -/
abbrev deeper := lift (V := Table.Val (R := F.rings)) (lift (V := fun _ : Bytes => Out) (below X L opens Z w emb ans))

theorem serve_outside (x : Prog (K.Port B) (Port.Ans RB) α) (s) :
    (outside L x).serve (deeper X L opens Z w emb ans) s = port ((x.serve (Run.Stack.bare K X opens Z w) s).via emb) := by
  rw [outside, First.Swap.serve_port, serve_via, via_serve]
  exact congrArg (fun h => port (x.serve h s)) (funext fun c => funext fun s => serve_call ..)
theorem serve_seen (z : Table F.rings) (s) : (look z : Code B RB L _).serve (deeper X L opens Z w emb ans) s = (·, s) <$> look z := serve_call ..
theorem serve_peek (j m s) : (outside L (K.run (RB := RB) (.peek j m true))).serve (deeper X L opens Z w emb ans) s =
    (·, s) <$> port (emb (.inl (.peek j m true))) := by
  have e : Run.Stack.bare K X opens Z w (.top (.inr (.run (.peek j m true)))) s = (·, s) <$> call (R := Both.Ans _) (.inl (.peek j m true)) := rfl
  rw [serve_outside, Frame.Supply.run, serve_call, e, via_map, via_call, First.Swap.port_map]
theorem serve_under (k z s) : (under (RB := RB) L k z).serve (deeper X L opens Z w emb ans) s = (·, s) <$> port (ans (k, z)) := by
  rw [under, First.Swap.serve_port, serve_call]; exact First.Swap.port_map ..
theorem serve_older {g : (c : (K.Port B ⊕ Bytes) ⊕ Table F.rings) → Code B RB L (Two (Two (Port.Ans RB) fun _ => Out) Table.Val c)}
    (g₁ : ∀ c, g (.inl (.inl c)) = outside L (call c)) (g₂ : ∀ z, g (.inl (.inr z)) = outer (.inr z)) (g₃ : ∀ z, g (.inr z) = look z)
    (y : First.Code F (K.Port B) (Port.Ans RB) α) (s) :
    (y.via g).serve (deeper X L opens Z w emb ans) s = lifted emb (y.serve (lift (lift (Run.Stack.bare K X opens Z w))) s) := by
  rw [serve_via, lifted, via_serve]
  refine congrArg (y.serve · s) (funext fun c => funext fun s => ?_)
  rcases c with (c | z) | z
  · rw [g₁, serve_outside, serve_call]
    simp only [lift, port, via_via, via_call]
  · rw [g₂]; exact First.Swap.serve_hashed ..
  · rw [g₃]; exact First.Swap.serve_look ..
variable {L Z w o} in
theorem Sure.home_step {u : Full Z} (h : Sure Z u) {s' : K.Memory Z} (e : Step u.1.2.1 s') {j} (hj : j ∈ u.1.2.2.keyed) :
    keysOf Z w L.toLayer s' j = keysOf Z w L.toLayer u.1.2.1 j := by
  funext i; simp only [keysOf, known_step K Z w (e.2 (h.firm j (h.keyed j hj).2))]

variable {u : Full Z} (sure : Sure Z u) (nm : ℕ → Option (ℕ → Named F.rings))
include sure in
theorem home_ext {v : Full Z} {H} (e : H = dress (fun _ => none) (v.1.1.kept + v.1.2.2.kept) v.1.1) (k : v.1.2.2.keyed = u.1.2.2.keyed) (st : Step u.1.2.1 v.1.2.1) :
    ({ home L Z w o nm u with toHome := H, pool := v.2.1, log := v.2.2 } : Home L) = home L Z w o (fun _ => none) v := by
  simp only [home, e, k]
  congr 1; funext j
  exact ite_congr rfl (fun hj => by rw [sure.home_step st hj]) fun _ => rfl
include sure in
theorem plain_seen {x : Turn F (K.Post B)} (hx : isAfter (.inr x) = false) :
    (fun r => (r.1.1, wipe L Z (r.1.2, r.2))) <$> (plain panel L ν N key x (home L Z w o nm u)).serve (deeper X L opens Z w emb ans) u.1.2.1 =
      (fun r => (r.1, seen L Z w o (r.2, u.2))) <$> lifted emb (common panel X L opens Z w ν N key (.inr (.inl x)) u.1) := by
  let E : Ports F C C' _ _ _ _ _ := { Supplied.ports K B RB with toPorts := K.barring B RB {L.label} }
  let kp := u.1.1.kept + u.1.2.2.kept
  have main {x : Turn F (K.Post B)} (hx : isAfter (.inr x) = false) (hc : ∀ j m a, x = .collect j m a → a = u.1.2.2.points X ((u.1.2.2.runs j m).getD 0)) :
      (fun r => (r.1.1, ({ home L Z w o nm u with toHome := r.1.2 }, r.2))) <$> lifted emb
        (((fun r => (r.1, dress (fun _ => none) kp r.2)) <$> hosting panel N ν E key (.inr x) u.1.1).serve (lift (lift (Run.Stack.bare K X opens Z w))) u.1.2.1) =
      (fun r => (r.1, seen L Z w o (r.2, u.2))) <$> lifted emb (common panel X L opens Z w ν N key (.inr (.inl x)) u.1) := by
    rw [serve_map, host_barred panel X L opens Z w ν N key hx, ← relay_bare panel X L opens Z w hx u.1.2 hc, serve_map]
    have := leaves_of_map (common_leaves panel X L opens Z w ν N key hx sure.firm)
    simp only [lifted, common, via_map, Functor.map_map]
    refine map_congr_leaves (Ends.via this _) fun r y => congrArg (r.1.1, ·) (Prod.ext ?_ rfl)
    exact home_ext L Z w o sure nm (v := ((r.2, r.1.2), u.2)) (by rw [show r.2.kept = _ from y.2.2, show r.1.2.2.kept = _ from y.1.2.2]) y.1.2.1 y.1.1.2
  have e : (fun r => (r.1.1, wipe L Z (r.1.2, r.2))) <$> (plain panel L ν N key x (home L Z w o nm u)).serve (deeper X L opens Z w emb ans) u.1.2.1 =
      (fun r => (r.1.1, ({ home L Z w o nm u with toHome := r.1.2 }, r.2))) <$> lifted emb
        (((fun r => (r.1, unname r.2)) <$> hosting panel N ν E key (.inr x) (dress nm kp u.1.1)).serve (lift (lift (Run.Stack.bare K X opens Z w))) u.1.2.1) := by
    rw [plain, serve_map, serve_older X L opens Z w emb ans (fun _ => rfl) (fun _ => rfl) (fun _ => rfl), serve_map, lifted, lifted, via_map, Functor.map_map, Functor.map_map]; rfl
  rw [e, hosting_dress panel N ν E key _ hx]
  by_cases c : ∃ j m a, x = .collect j m a
  · obtain ⟨j, m, a, rfl⟩ := c
    rw [collect_named panel N ν E key u.1.1 j m a (u.1.2.2.points X ((u.1.2.2.runs j m).getD 0))]
    exact main rfl (by rintro _ _ _ ⟨⟩; rfl)
  · exact main hx fun j m a y => absurd ⟨j, m, a, y⟩ c

theorem home_keys {j} (hj : j ∈ u.1.2.2.keyed) : ((home L Z w o nm u).keys j).getD (Classical.arbitrary _) = (keysOf Z w L.toLayer u.1.2.1 j, o j) := by
  simp only [home, if_pos hj, Option.getD_some]
theorem home_none (j) : (home L Z w o nm u).keys j ≠ none ↔ j ∈ u.1.2.2.keyed := by
  by_cases h : j ∈ u.1.2.2.keyed <;> simp [home, h]
variable {L Z w o pad ans} (fits : Answers L Z w o pad ans)
include fits
theorem pad_seen (s j i c d) (l : Label F.rings) : (padFor (m := Code B RB L) (under L (keysOf Z w L.toLayer s j i)) s(j, i) c d l).serve
    (deeper X L opens Z w emb ans) s = (·, s) <$> padFor (m := First.Code F Q A) (asked L Z w pad s j i) s(j, i) c d l := by
  cases l <;> exact (serve_under ..).trans (congrArg _ (fits.pair _ _ _ _ rfl))
theorem hand_seen (s j i a b c g n) (e : s(a, b) = s(j, i)) (y : Lot) : (handFor (m := Code B RB L) (under L (keysOf Z w L.toLayer s j i)) a b c g n y).serve
    (deeper X L opens Z w emb ans) s = (·, s) <$> handFor (m := First.Code F Q A) (asked L Z w pad s j i) a b c g n y := by
  cases y <;> exact (serve_under ..).trans (congrArg _ (fits.pair _ _ _ _ (congrArg _ e)))
theorem send_seen (r j) (l : Label F.rings) (hj : j ∈ u.1.2.2.keyed) (hc : (∃ a v e, l = .answer a v e) → j ∉ C) :
    ((home L Z w o nm u).send (RB := RB) panel key r j l).serve (deeper X L opens Z w emb ans) u.1.2.1 =
      (fun m => ((m + extra panel L Z w u.1.2 j l, { home L Z w o nm u with log := title (digests u.1.1 j) l :: u.2.2 }), u.1.2.1)) <$>
        sendOn panel L Z w pad (stored Z) key u r j l := by
  have crew : (desk (home L Z w o nm u).base.toFront (home L Z w o nm u).more).crew r l = (desk u.1.1.base.toFront u.1.1.more).crew r l := by cases l <;> rfl
  simp only [Home.send, sendOn, serve_seq, map_bind, home_keys L Z w o nm hj, crew]
  erw [serve_seen, bind_map_left]
  refine congrArg _ (funext fun T => ?_)
  rw [send_serve panel (serve_seen X L opens Z w emb ans · _) _ _ _ l (fun ξ => rfl)
      (fun i => pad_seen X opens emb fits ..) (fun i y => hand_seen X opens emb fits _ j i _ _ _ _ _ Sym2.eq_swap y)
      fun h => (serve_under ..).trans (by rw [fits.own _ _ (hc h)]), bind_map_left]
  cases l <;> simp only [serve_pure, Functor.map_map, sub_add_cancel, Bool.false_eq_true, if_true, if_false, stored, pure_bind] <;> exact bind_pure_comp ..
include sure
omit fits in
theorem collect_seen (j n m) : (fun r => (r.1.1, wipe L Z (r.1.2, r.2))) <$> (turn panel L ν N key (.inl (.collect j n m)) (home L Z w o nm u)).serve
    (deeper X L opens Z w emb ans) u.1.2.1 = (fun r => (r.1, seen L Z w o r.2)) <$> collectBy (RB := RB) panel X L opens Z w ν N key (wayOn panel L Z w emb pad) j n u := by
  have := plain_seen panel X L opens Z w ν N o key emb ans sure nm (x := .collect j n fun _ => {}) rfl
  let k (r : Prop × Home L × K.Memory Z) : First.Code F Q A (Prop × Home L × K.Memory Z) := if r.1 then (fun x => (r.1, { r.2.1 with
    pool := update r.2.1.pool j (update (r.2.1.pool j) ((batchOf u.1.1 j n).getD 0) (Option.getD x fun _ => none)) }, r.2.2)) <$>
      port (emb (.inl (.peek j n true))) else pure r
  refine Eq.trans ?_ ((congrArg (· >>= k) this).trans ?_)
  · simp only [turn, serve_seq, map_bind, bind_map_left]
    refine congrArg _ (funext fun r => ?_)
    simp only [k]
    split
    · rw [serve_seq]
      erw [serve_peek, bind_map_left, map_bind]
      exact bind_pure_comp ..
    · rfl
  · simp only [collectBy, map_bind, bind_map_left]
    refine congrArg _ (funext fun r => ?_)
    simp only [k]
    split
    · rw [map_bind]; exact (bind_pure_comp ..).symm
    · rfl
omit fits in
theorem derive_seen (j) : (fun r => (r.1.1, wipe L Z (r.1.2, r.2))) <$> (ahead panel L ν N o key (.inr (.inr j)) (home L Z w o nm u)).serve
    (deeper X L opens Z w emb ans) u.1.2.1 =
    (fun r => (r.1, seen L Z w o (r.2, u.2))) <$> lifted emb (common (RB := RB) panel X L opens Z w ν N key (.inr (.inr j)) u.1) := by
  have e : (L.derive j).serve (Run.Stack.bare K X opens Z w) u.1.2.1 = ((L.derive (RB := RB) j).serve (K.stack X opens Z w) u.1.2.1).via Enters.drop :=
    (via_serve ..).symm
  simp only [ahead, common, relay, down, serve_ite, serve_map, serve_outside, e, derive_eq, serve_pure, via_pure, map_pure, lifted, port]
  by_cases d : 1 < p.N ∧ Run.Stack.Admitted u.1.2.1 j <;> by_cases h : j ∈ u.1.2.2.keyed
  · rw [if_neg ((home_none L Z w o nm j).2 h), if_pos d]
    simp only [reduceCtorEq, if_false, Set.insert_eq_of_mem h, ne_eq, not_false_eq_true]
    rfl
  · rw [if_pos (not_not.1 fun y => h ((home_none L Z w o nm j).1 y)), if_pos d]
    refine (map_pure ..).trans (congrArg Prog.ret (Prod.ext rfl (Prod.ext ?_ rfl)))
    simp only [wipe, seen, home, reduceCtorEq, if_false]
    congr 1; funext l
    by_cases z : l = j <;> simp [z]
  · exact absurd (sure.keyed j h) d
  · rw [if_pos (not_not.1 fun y => h ((home_none L Z w o nm j).1 y)), if_neg d]
    refine (map_pure ..).trans (congrArg Prog.ret (Prod.ext rfl (Prod.ext ?_ rfl)))
    simp only [wipe, seen, home, if_true]
    congr 1; funext l
    by_cases z : l = j <;> simp [z, h]
omit sure in
theorem deposit_seen (j y m) : (fun r => (r.1.1, wipe L Z (r.1.2, r.2))) <$> (turn panel L ν N key (.inl (.deposit j y m)) (home L Z w o nm u)).serve
    (deeper X L opens Z w emb ans) u.1.2.1 = (fun r => (r.1, seen L Z w o r.2)) <$> depositBy panel X L Z w key (wayOn panel L Z w emb pad) j y u := by
  simp only [turn, depositBy]
  by_cases h : j ∈ u.1.2.2.keyed ∧ ∃ c, Deposits panel C u.1.1.base.toFront u.1.1.more j y c
  · rw [dif_pos h, dif_pos ⟨(home_none L Z w o nm j).2 h.1, h.2⟩, home_keys L Z w o nm h.1]
    simp only [wayOn, giveOn, stored, pure_bind, serve_seq, map_bind, serve_pure, map_pure, sub_add_cancel]
    erw [serve_each (g := fun l => if l ∈ p.signers h.2.choose then handFor (m := First.Code F Q A) (asked L Z w pad u.1.2.1 j l) j l h.2.choose (helps u.1.1 j)
      (lot (desk u.1.1.base.toFront u.1.1.more) y).2.1 y else pure 0) fun l => by
        rw [serve_ite, apply_ite (Functor.map _)]
        exact ite_congr rfl (fun _ => hand_seen X opens emb fits _ j l _ _ _ _ _ rfl y) fun _ => rfl, bind_map_left]
    refine congrArg _ (funext fun a => congrArg Prog.ret (Prod.ext (congrArg some ?_) rfl))
    exact (sub_add_cancel ..).symm
  · rw [dif_neg h, dif_neg fun z => h ⟨(home_none L Z w o nm j).1 z.1, z.2⟩]; rfl
theorem answer_seen (a j e) : (fun r => (r.1.1, wipe L Z (r.1.2, r.2))) <$> (turn panel L ν N key (.inl (.answer a j e)) (home L Z w o nm u)).serve
    (deeper X L opens Z w emb ans) u.1.2.1 = (fun r => (r.1, seen L Z w o r.2)) <$> answerBy panel L Z w key (wayOn panel L Z w emb pad) a j e u := by
  simp only [turn, answerBy, show (home L Z w o nm u).base = u.1.1.base from rfl]
  rcases hv : u.1.1.base.desk.book.releases a j with _ | v
  · rfl
  rcases hr : u.1.1.base.desk.book.requests[a.1]? with _ | r
  · rfl
  dsimp only
  rw [serve_ite, apply_ite (Functor.map _), apply_ite (Functor.map _)]
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  rw [serve_map, send_seen panel X opens key emb nm fits r j _ (sure.released a j (by simp [hv])) fun _ =>
    (mem_sdiff.1 (sure.owned.attempt (sure.owned.releases a j v hv).1 hr).1).2]
  simp only [Functor.map_map]
  rfl

end MoulinCores.Run.First.Keyed
