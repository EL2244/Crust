import Refine.Seed.Proof.BatchTop.TwinsTree
import Refine.Seed.Proof.BatchTop.TwinsBlind
import Refine.Seed.Proof.BatchTop.TwinsRead
import Refine.Seed.Proof.SessionTop.Rare

/-! # BatchTop: two parts that agree on their bytes have one ciphertext and the same blinding values -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop

variable {st : setup.Setup} {G : Given st}

/-- The round makes two parts that differ only where the code sends nothing. -/
def TwinAt (z : CDraws G) (g : Ghost G) : CCall G → Prop
  | .round j b => ¬ Closed (keysOf G z.2.1) j g.σ ∧
      ∃ p ∈ fresh z.2.2.1 z.2.2.2 (keysOf G z.2.1) j (Rust.nats b.val) z.1 g,
      ∃ p' ∈ fresh z.2.2.1 z.2.2.2 (keysOf G z.2.1) j (Rust.nats b.val) z.1 g, p ≠ p' ∧
        cutPart (committee st \ (g.σ.mem j).out).card p = cutPart (committee st \ (g.σ.mem j).out).card p'
  | _ => False
/-- Such a round came before any meeting or forgery. -/
def Twinned (z : CDraws G) (cs : List (CCall G)) : Prop :=
  ∃ c ys, c :: ys <:+ cs ∧ ¬ (gOn z ys).met ∧ ¬ (gOn z ys).forged ∧ TwinAt z (gOn z ys) c

namespace Twins
open Finset _root_.Seed Refine.Seed.SessionTop.Proof.Cells
open _root_.Refine.Seed.SessionTop (Posts Vk ofBlock toBlock Block Ct)
open _root_.Refine.Seed.SessionTop.Proof.Machine (Bytes nats_bytes in_sdiff filter_same present_length)
open _root_.Refine.Seed.Session (parties present)
open _root_.Refine.Seed.Session.Proof (mem_present parties_length)
open _root_.Seed.Phase (Member Scene joinsIn seedsIn view frameOf catchUp parts nodes late)
open _root_.Seed.Phase.Real (CoinAt serveD)
open scoped ENNReal

variable (st) in
/-- The address of a ciphertext's coins: batch, joins, dealer, seed and receiver. -/
abbrev Cell := CoinAt F Key (Block 1568) st.f.val
def withCoins (y : Y G) (u : Cell st → Key) : Y G := ((y.1.1, y.1.2.1, u), y.2)
variable (G) in
def enc (u : Cell st → Key) (ek : Block 1568) (a : Cell st) : Ct × Key := (kem G).encaps ek (u a)
variable (G) in
/-- The ciphertext that the coins v give at the address a, if its key passes the check. -/
def shows (a : Cell st) (v : Key) : Option Ct :=
  (a.1.2 a.2.2.2).bind fun ek => if G.base.S.kemValid (ofBlock ek) then some ((kem G).encaps ek v).1 else none

variable {T : Posts} {Nm : Names st} {vk : Holder → Vk} {y : Y G} {g : Ghost G} {j : F} {b : List ℕ} {u u' : Cell st → Key}
theorem host_coins : host (withCoins y u) = rehost (host y) (enc G u) := rfl
theorem contexts_coins {known m t} : contexts T Nm vk known m t j b (withCoins y u) = contexts T Nm vk known m t j b y := by
  funext s
  unfold contexts
  rw [host_coins]
  rfl
theorem inbox_coins : inboxOf T Nm vk j b (withCoins y u) g = inboxOf T Nm vk j b y g := by
  unfold inboxOf inbox
  rw [contexts_coins]; rfl
theorem trail_coins {known m t m'} : trailTo T Nm vk known m t j b (withCoins y u) m' = trailTo T Nm vk known m t j b y m' := by
  unfold trailTo
  rw [contexts_coins]; rfl

variable (T Nm vk y g j b) in
/-- The dealers and seeds whose dealings a round makes or makes again. -/
def dealers : List (F × Key) :=
  let m := g.σ.mem j
  if m.last = some .reveal then
    present (parties st) (seedsIn (host y).plan m (view (host y).plan m (inboxOf T Nm vk j b y g)).1)
  else [(j, y.1.1 (m.batch, m.out) j)]
variable (T Nm vk y g j b) in
def cellAt (i : F) (s : Key) (r : F) : Cell st :=
  ((((g.σ.mem j).batch, (g.σ.mem j).out), (host y).listed (g.σ.mem j) (inboxOf T Nm vk j b y g)), i, s, r)
variable (T Nm vk y g) in
/-- The coins that a call reads. -/
def cells : CCall G → List (Cell st)
  | .round j b => (dealers T Nm vk y g j (Rust.nats b.val)).flatMap fun d =>
      (parties st).map (cellAt T Nm vk y g j (Rust.nats b.val) d.1 d.2)
  | .game (.peek (.coins a)) => [a]
  | _ => []
/-- The joins that members hold name parties, with keys that pass the check. -/
def Kept (g : Ghost G) : Prop := ∀ l, ∀ J ∈ (g.σ.mem l).joins, Valid G J

theorem valid_getD {o : Option (F → Option (Block 1568))} (h : ∀ J ∈ o, Valid G J) : Valid G (o.getD fun _ => none) := by
  cases o with
  | none => exact nofun
  | some J => exact h J rfl
/-- A dealing that the round reads runs under the listed joins, which are valid, and its dealer is listed. -/
theorem reads_spec (k : Kept g) (hb : Bytes b) {fr i s}
    (h : Reads (host y).plan ((host y).env j) (g.σ.mem j) (inboxOf T Nm vk j b y g) fr i s) :
    fr.joins = (host y).listed (g.σ.mem j) (inboxOf T Nm vk j b y g) ∧ Valid G fr.joins ∧
      (i, s) ∈ dealers T Nm vk y g j b := by
  unfold dealers _root_.Seed.Phase.Host.listed
  rcases h with ⟨hl, rfl, rfl, rfl⟩ | ⟨hl, rfl, rfl, rfl⟩ | ⟨hl, rfl, hs⟩ <;> dsimp only
  · rw [if_pos hl, if_neg (by simp [hl])]
    exact ⟨rfl, valid_joins hb _, List.mem_singleton_self _⟩
  · rw [if_neg (by simp [hl]), if_neg (by simp [hl]), if_neg (by simp [hl])]
    exact ⟨rfl, valid_getD (k _), List.mem_singleton_self _⟩
  · rw [if_neg (by simp [hl]), if_pos hl, if_pos hl]
    refine ⟨rfl, valid_getD fun J e => ?_, mem_present.2 ⟨?_, hs⟩⟩
    · rcases catchUp_joins (q := (host y).plan) (m := g.σ.mem j) (x := inboxOf T Nm vk j b y g) with a | a <;>
        rw [a] at e
      · exact k j J e
      · exact Option.some.inj e ▸ valid_joins hb _
    · unfold seedsIn at hs
      split_ifs at hs with a
      exact List.mem_toFinset.1 (in_sdiff.1 a).1

section Round
variable {b : Slice U8} (k : Kept g) (e : ∀ a ∈ cells T Nm vk y g (.round j b), u' a = u a)
include k e
theorem agree (fr i s) (h : Reads (host y).plan ((host y).env j) ((unfiltered g.σ).mem j)
    ((host y).filtered (unfiltered g.σ) (inboxOf T Nm vk j (Rust.nats b.val) y g)) fr i s) :
    Agree (host y).plan (enc G u) (enc G u') ((host y).tablesOf ((unfiltered g.σ).mem j)
      ((host y).filtered (unfiltered g.σ) (inboxOf T Nm vk j (Rust.nats b.val) y g))) fr i s := by
  rw [show (host y).filtered (unfiltered g.σ) (inboxOf T Nm vk j (Rust.nats b.val) y g) = _ from filtered_inbox _] at h ⊢
  obtain ⟨-, h2, h3⟩ := reads_spec k (nats_bytes _) h
  intro l ek hk
  exact congrArg ((kem G).encaps ek) (e (cellAt T Nm vk y g j _ i s l)
    (List.mem_flatMap.2 ⟨_, h3, List.mem_map_of_mem (h2 l ek hk).1⟩))
theorem outcome_eq : outcome T Nm vk j (Rust.nats b.val) (withCoins y u') g =
    outcome T Nm vk j (Rust.nats b.val) (withCoins y u) g := by
  unfold outcome
  rw [inbox_coins, inbox_coins, host_coins, host_coins, out_eq (agree k e)]
end Round

def strip (g : Ghost G) : Ghost G := { g with met := False, forged := False }
def put (z : CDraws G) (u : Cell st → Key) : CDraws G := (withCoins z.1 u, z.2)
/-- The machine's game, with no marks. -/
def play (z : CDraws G) (g : Ghost G) (c : CCall G) : c.Reply × Ghost G :=
  (mReply z g c, strip (mNext z.2.2.1 z.2.2.2 (keysOf G z.2.1) z.1 g c))
def named (z : CDraws G) (g : Ghost G) (c : CCall G) : List (Cell st) :=
  cells z.2.2.1 z.2.2.2 (keysOf G z.2.1) z.1 g c

theorem serve_eq {c σ} (nb : ¬ Bare c) (e : ∀ a ∈ cells T Nm vk y g (.game c), u' a = u a) :
    serveD (kem G) (withCoins y u').1 y.2.1 y.2.2 c σ = serveD (kem G) (withCoins y u).1 y.2.1 y.2.2 c σ := by
  cases c with
  | act a =>
    show ((host (withCoins y u')).reply σ a, (host (withCoins y u')).step σ a) =
      ((host (withCoins y u)).reply σ a, (host (withCoins y u)).step σ a)
    rw [host_coins, host_coins]
    exact act_eq fun j x w => nb (w ▸ trivial)
  | peek a =>
    show (a.answer (withCoins y u').1 y.2.1 ((host (withCoins y u')).Read σ) σ.secret.join, σ) =
      (a.answer (withCoins y u).1 y.2.1 ((host (withCoins y u)).Read σ) σ.secret.join, σ)
    rw [host_coins, host_coins, read_eq]
    cases a with
    | coins a => exact congrArg (·, σ) (e a List.mem_cons_self)
    | _ => rfl
  | _ => rfl

theorem coins_snd : (withCoins y u).2 = y.2 := rfl
theorem silent_eq {q : _root_.Seed.Phase.Plan F (τ G)} {en en' m i m'} :
    silent m (rekem q en') i m' = silent m (rekem q en) i m' := rfl

variable {z : CDraws G} {c : CCall G}
theorem play_eq (k : Kept g) (e : ∀ a ∈ named z g c, u' a = u a) : play (put z u') g c = play (put z u) g c := by
  cases c with
  | game c =>
    simp only [play, mReply, mNext, put, answer, moved]
    by_cases nb : Bare c
    · simp only [if_pos nb]
    · simp only [if_neg nb]
      rw [show (withCoins z.1 u').2 = z.1.2 from rfl, show (withCoins z.1 u).2 = z.1.2 from rfl, serve_eq nb e]
  | round j b =>
    have o := outcome_eq k e
    have s := step_eq (agree k e)
    simp only [play, mReply, mNext, put, answer, asked, moved, o, coins_snd]
    generalize outcome _ _ _ j _ (withCoins z.1 u) g = w
    rcases w with _ | _ | _ | ⟨m', _ | p⟩ <;>
      simp only [strip, inbox_coins, trail_coins, host_coins, s, family_eq (g := host z.1) (en := enc G u) (en' := enc G u')]
    exact congrArg (fun a => (some a, _)) silent_eq
  | _ => rfl

theorem named_put : named (put z u) = named z := by
  funext g c
  cases c with
  | round j b =>
    simp only [named, cells, put, dealers]
    unfold cellAt
    rw [inbox_coins, host_coins]
    rfl
  | game c =>
    cases c with
    | peek a => cases a <;> rfl
    | _ => rfl
  | _ => rfl

theorem dealers_length (hn : 1 ≤ st.n.val) : (dealers T Nm vk y g j b).length ≤ st.n.val := by
  unfold dealers
  dsimp only
  split
  · exact (present_length ..).trans parties_length.le
  · exact hn
theorem named_length (hn : 1 ≤ st.n.val) :
    (named z g c).length ≤ 1 + if (c matches .round ..) then st.n.val ^ 2 else 0 := by
  cases c with
  | game c =>
    cases c with
    | peek a => cases a <;> simp [named, cells]
    | _ => simp [named, cells]
  | round j b =>
    refine le_add_left ((flat_le (m := st.n.val) fun _ => by rw [List.length_map, parties_length]).trans ?_)
    rw [if_pos rfl, sq]
    exact Nat.mul_le_mul_right _ (dealers_length hn)
  | _ => simp [named, cells]

/-! ## The same for blinding values -/

variable (st) in
/-- The address of a dealing's blinding values: batch, joins, dealer and seed. -/
abbrev Spot := (_root_.Seed.Phase.Name F st.f.val × (F → Option (Block 1568))) × F × Key
def withBlind (y : Y G) (v : Spot st → Fin 36 → F) : Y G := (y.1, (y.2.1.1, fun r i s => v (r, i, s)), y.2.2)
def putB (z : CDraws G) (v : Spot st → Fin 36 → F) : CDraws G := (withBlind z.1 v, z.2)
def blindOf (z : CDraws G) (a : Spot st) : Fin 36 → F := z.1.2.1.2 a.1 a.2.1 a.2.2
variable (T Nm vk y g j b) in
def spotAt (d : F × Key) : Spot st :=
  ((((g.σ.mem j).batch, (g.σ.mem j).out), (host y).listed (g.σ.mem j) (inboxOf T Nm vk j b y g)), d)
/-- The blinding values that a call reads. -/
def spots (z : CDraws G) (g : Ghost G) : CCall G → List (Spot st)
  | .round j b => (dealers z.2.2.1 z.2.2.2 (keysOf G z.2.1) z.1 g j (Rust.nats b.val)).map
      (spotAt z.2.2.1 z.2.2.2 (keysOf G z.2.1) z.1 g j (Rust.nats b.val))
  | .game (.peek (.dealt r i s)) => [(r, i, s)]
  | _ => []
variable {v v' : Spot st → Fin 36 → F}
theorem host_blind : host (withBlind y v) = blindHost (host y) fun n J i s => v ((n, J), i, s) := rfl
theorem contexts_blind {known m t} :
    contexts T Nm vk known m t j b (withBlind y v) = contexts T Nm vk known m t j b y := by
  funext s
  unfold contexts
  rw [host_blind]
  rfl
theorem inbox_blind : inboxOf T Nm vk j b (withBlind y v) g = inboxOf T Nm vk j b y g := by
  unfold inboxOf inbox
  rw [contexts_blind]; rfl
theorem trail_blind {known m t m'} :
    trailTo T Nm vk known m t j b (withBlind y v) m' = trailTo T Nm vk known m t j b y m' := by
  unfold trailTo
  rw [contexts_blind]; rfl
theorem same_blind {b : Slice U8} (k : Kept g) (e : ∀ a ∈ spots z g (.round j b), v' a = v a) (fr i s)
    (h : Reads (host z.1).plan ((host z.1).env j) ((unfiltered g.σ).mem j) ((host z.1).filtered (unfiltered g.σ)
      (inboxOf z.2.2.1 z.2.2.2 (keysOf G z.2.1) j (Rust.nats b.val) z.1 g)) fr i s) :
    v' ((_root_.Seed.Phase.nameOf (host z.1).plan ((unfiltered g.σ).mem j), (host z.1).listed ((unfiltered g.σ).mem j)
      ((host z.1).filtered (unfiltered g.σ) (inboxOf z.2.2.1 z.2.2.2 (keysOf G z.2.1) j (Rust.nats b.val) z.1 g))), i, s) =
    v ((_root_.Seed.Phase.nameOf (host z.1).plan ((unfiltered g.σ).mem j), (host z.1).listed ((unfiltered g.σ).mem j)
      ((host z.1).filtered (unfiltered g.σ) (inboxOf z.2.2.1 z.2.2.2 (keysOf G z.2.1) j (Rust.nats b.val) z.1 g))), i, s) := by
  rw [show (host z.1).filtered (unfiltered g.σ) (inboxOf z.2.2.1 z.2.2.2 (keysOf G z.2.1) j (Rust.nats b.val) z.1 g) = _
    from filtered_inbox _] at h ⊢
  exact e _ (List.mem_map_of_mem (reads_spec k (nats_bytes _) h).2.2)
theorem blind_parts : (withBlind y v).1 = y.1 ∧ (withBlind y v).2.2 = y.2.2 := ⟨rfl, rfl⟩
theorem blind_family {h : _root_.Seed.Phase.Host F (τ G)} {B σ} : (blindHost h B).family σ = h.family σ := rfl
theorem playB_eq (k : Kept g) (e : ∀ a ∈ spots z g c, v' a = v a) : play (putB z v') g c = play (putB z v) g c := by
  cases c with
  | game c =>
    simp only [play, mReply, mNext, putB, answer, moved]
    by_cases nb : Bare c
    · simp only [if_pos nb]
    · simp only [if_neg nb]
      suffices w : serveD (kem G) (withBlind z.1 v').1 (withBlind z.1 v').2.1 (withBlind z.1 v').2.2 c g.σ =
        serveD (kem G) (withBlind z.1 v).1 (withBlind z.1 v).2.1 (withBlind z.1 v).2.2 c g.σ by rw [w]
      cases c with
      | act a =>
        show ((host (withBlind z.1 v')).reply g.σ a, (host (withBlind z.1 v')).step g.σ a) =
          ((host (withBlind z.1 v)).reply g.σ a, (host (withBlind z.1 v)).step g.σ a)
        rw [host_blind, host_blind]
        exact act_blind fun j x w => nb (w ▸ trivial)
      | peek a =>
        cases a with
        | dealt r i s => exact congrArg (fun b => ((z.1.2.1.1 r i s, b), g.σ)) (e _ List.mem_cons_self)
        | _ => rfl
      | _ => rfl
  | round j b =>
    have o : outcome z.2.2.1 z.2.2.2 (keysOf G z.2.1) j (Rust.nats b.val) (withBlind z.1 v') g =
        outcome z.2.2.1 z.2.2.2 (keysOf G z.2.1) j (Rust.nats b.val) (withBlind z.1 v) g := by
      unfold outcome
      rw [inbox_blind, inbox_blind, host_blind, host_blind,
        out_blind (g := host z.1) (B := fun n J i s => v ((n, J), i, s)) (B' := fun n J i s => v' ((n, J), i, s)) (same_blind k e)]
    have s := step_blind (g := host z.1) (B := fun n J i s => v ((n, J), i, s)) (B' := fun n J i s => v' ((n, J), i, s)) (same_blind k e)
    simp only [play, mReply, mNext, putB, answer, asked, moved, o, blind_parts.2]
    generalize outcome _ _ _ j _ (withBlind z.1 v) g = w
    rcases w with _ | _ | _ | ⟨m', _ | p⟩ <;>
      simp only [strip, inbox_blind, trail_blind, host_blind, s, blind_family]
    rfl
  | _ => rfl
theorem spots_put : spots (putB z v) = spots z := by
  funext g c
  cases c with
  | round j b =>
    simp only [spots, putB, dealers]
    unfold spotAt
    rw [inbox_blind, host_blind]
    rfl
  | game c =>
    cases c with
    | peek a => cases a <;> rfl
    | _ => rfl
  | _ => rfl
theorem spots_strip : spots z (strip g) c = spots z g c := by
  cases c with
  | round j b => exact congrArg₂ List.map (funext fun _ => rfl) rfl
  | game c =>
    cases c with
    | peek a => cases a <;> rfl
    | _ => rfl
  | _ => rfl
theorem spots_length (hn : 1 ≤ st.n.val) :
    (spots z g c).length ≤ 1 + if (c matches .round ..) then st.n.val else 0 := by
  cases c with
  | game c =>
    cases c with
    | peek a => cases a <;> simp [spots]
    | _ => simp [spots]
  | round j b => exact le_add_left ((List.length_map _).trans_le (dealers_length hn))
  | _ => simp [spots]

theorem outcome_moves {m' o} (h : outcome T Nm vk j b y g = .moves m' o) :
    (host y).out (unfiltered g.σ) j (inboxOf T Nm vk j b y g) = some (m', o) ∧
    _root_.Seed.Phase.round (host y).plan ((host y).tablesOf (g.σ.mem j) (inboxOf T Nm vk j b y g)) ((host y).env j)
      (g.σ.mem j) (inboxOf T Nm vk j b y g) = some (m', o) := by
  unfold outcome at h
  split_ifs at h
  split at h
  · cases h
  rename_i a
  cases h
  refine ⟨a, ?_⟩
  unfold _root_.Seed.Phase.Host.out at a
  dsimp only at a
  rw [show (host y).filtered (unfiltered g.σ) (inboxOf T Nm vk j b y g) = _ from filtered_inbox _] at a
  exact (Option.ite_none_right_eq_some.1 a).2

theorem kept_next (k : Kept g) (c) : Kept (mNext T Nm vk y g c) := by
  cases c with
  | game c =>
    simp only [mNext, moved]
    split
    · exact k
    · rename_i nb
      cases c with
      | act a =>
        cases a with
        | round => exact absurd trivial nb
        | fix => exact absurd trivial nb
        | corrupt l =>
          intro i
          show ∀ J ∈ (((host y).step g.σ (.corrupt l)).mem i).joins, _
          unfold _root_.Seed.Phase.Host.step
          dsimp only
          split_ifs <;> exact k i
        | erase l => exact k
      | _ => exact k
  | round j b =>
    simp only [mNext, moved]
    split <;> try exact k
    rename_i m' o h
    obtain ⟨h1, h2⟩ := outcome_moves h
    intro l
    show ∀ J ∈ (((host y).step (unfiltered g.σ) (.round j _)).mem l).joins, _
    rcases step_mem h1 l with ⟨rfl, e⟩ | e <;> rw [e]
    · rcases (round_keeps h2).1 with a | a | a <;> rw [a]
      exacts [k l, fun J w => Option.some.inj w ▸ valid_joins (nats_bytes _) _, nofun]
    · exact k l
  | fix r b =>
    intro l
    simp only [mNext, moved]
    split <;> exact k l
  | _ => exact k

theorem state_eq {X : Type} (P : X → CDraws G) {I D : Type} (e : (I → D) → X) (u cs) :
    state (fun u => play (P (e u))) { σ := .start G.first } u cs = strip (gOn (P (e u)) cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    show (play (P (e u)) (state (fun u => play (P (e u))) _ u cs) c).2 = strip (mNext _ _ _ _ (gOn (P (e u)) cs) c)
    rw [ih]
    generalize gOn (P (e u)) cs = g
    cases c with
    | game c => simp only [play, mNext, moved]; split <;> rfl
    | round j b =>
      simp only [play, mNext, moved]
      rw [show outcome _ _ _ j _ _ (strip g) = outcome _ _ _ j _ _ g from rfl]
      split <;> rfl
    | _ => rfl
theorem reply_strip : mReply z (strip g) c = mReply z g c := by cases c <;> rfl
theorem kept_after (cs) : Kept (gOn z cs) := by
  induction cs with
  | nil => exact nofun
  | cons c cs ih => exact kept_next ih c

/-- A part that the round makes holds the ciphertext that its address shows. -/
theorem fresh_shows {p} (h : p ∈ fresh T Nm vk j b y g) :
    ∃ fr i s r, Reads (host y).plan ((host y).env j) (g.σ.mem j) (inboxOf T Nm vk j b y g) fr i s ∧ r ∈ parties st ∧
      parts (host y).plan ((host y).tablesOf (g.σ.mem j) (inboxOf T Nm vk j b y g)) fr i s r = some p := by
  unfold fresh at h
  dsimp only at h
  split at h
  · rename_i hl
    obtain ⟨i, -, h⟩ := List.mem_flatMap.1 h
    obtain ⟨r, hr, h⟩ := List.mem_filterMap.1 h
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨_, i, s, r, .inr (.inr ⟨hl, rfl, hs⟩), hr, h⟩
  · split at h
    swap
    · cases h
    rename_i m' o a
    obtain ⟨r, hr, h⟩ := List.mem_filterMap.1 h
    rcases (round_keeps (outcome_moves a).2).2 o rfl with w | ⟨hl, w⟩ <;> rw [w] at h
    · cases h
    · exact ⟨_, _, _, r, .inl ⟨hl, rfl, rfl, rfl⟩, hr, h⟩

variable (G) in
/-- Two ciphertexts of one dealing, for two parties, are equal. -/
def Siblings (a : Cell st) (u : Key) (b : Cell st) (w : Key) : Prop :=
  (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1) ∧ a.2.2.2 ∈ parties st ∧ b.2.2.2 ∈ parties st ∧
    ∃ x, shows G a u = some x ∧ shows G b w = some x
def frameAt (y : Y G) (a : Spot st) : _root_.Seed.Phase.Frame F (τ G) :=
  frameOf (host y).plan { batch := a.1.1.1, out := a.1.1.2, joins := some a.1.2 }
/-- The blinding values of the rest that party r gets of the first sharing, if the dealer's are w. -/
def restAt (y : Y G) (a : Spot st) (w : Fin 36 → F) (r : F) : Fin 36 → F :=
  restOf (host y).plan (reblind ((host y).tables a.1.1 a.1.2) fun _ _ _ => w) (frameAt y a) a.2.1 a.2.2 r
/-- Two dealings give two parties rests with the same blinding values. -/
def Alike (z : CDraws G) (a : Spot st) (w : Fin 36 → F) (b : Spot st) (w' : Fin 36 → F) : Prop :=
  ∃ r ∈ parties st, ∃ r' ∈ parties st, r ∉ nodes (host z.1).plan (frameAt z.1 a) false a.2.1 ∧
    r' ∉ nodes (host z.1).plan (frameAt z.1 b) false b.2.1 ∧ restAt z.1 a w r = restAt z.1 b w' r'
theorem alike_put : Alike (putB z v) = Alike z := rfl

theorem late_keeps {q : _root_.Seed.Phase.Plan F (τ G)} {m x c s} :
    (late q m x c s).batch = m.batch ∧ (late q m x c s).out = m.out := by unfold late; split <;> exact ⟨rfl, rfl⟩
theorem catchUp_keeps {q : _root_.Seed.Phase.Plan F (τ G)} {m x} :
    (catchUp q m x).batch = m.batch ∧ (catchUp q m x).out = m.out := by
  unfold catchUp
  dsimp only
  split
  · exact late_keeps
  · exact ⟨late_keeps.1.trans (late_keeps.1.trans (late_keeps.1.trans late_keeps.1)),
      late_keeps.2.trans (late_keeps.2.trans (late_keeps.2.trans late_keeps.2))⟩
theorem frame_at (k : Kept g) (hb : Bytes b) {fr i s}
    (h : Reads (host y).plan ((host y).env j) (g.σ.mem j) (inboxOf T Nm vk j b y g) fr i s) :
    fr = frameAt y (spotAt T Nm vk y g j b (i, s)) := by
  have e := (reads_spec k hb h).1
  unfold frameAt spotAt
  dsimp only
  rw [← e]
  rcases h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
  · rfl
  · rfl
  · rw [← (catchUp_keeps (q := (host y).plan) (x := inboxOf T Nm vk j b y g)).1,
      ← (catchUp_keeps (q := (host y).plan) (x := inboxOf T Nm vk j b y g)).2]
    rfl
/-- A member that is streamed in the first sharing is streamed in the second. -/
theorem nodes_mono {fr i r} (h : r ∈ nodes (host y).plan fr false i) : r ∈ nodes (host y).plan fr true i := by
  refine (@mem_insert _ (_) _ _ _).2 (((@mem_insert _ (_) _ _ _).1 h).imp_right fun w => ?_)
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 w)
  exact List.mem_toFinset.2 (List.mem_map_of_mem (List.mem_range.2 ((List.mem_range.1 hl).trans_le
    (show st.f.val ≤ 2 * st.f.val by omega))))

theorem twin_near (k : Kept g) (h : TwinAt z g c) :
    Near (Siblings G) z.1.1.2.2 (named z g c) ∨ Near (Alike z) (blindOf z) (spots z g c) := by
  cases c <;> try exact h.elim
  rename_i j b
  obtain ⟨-, p, hp, p', hp', ne, e⟩ := h
  have hb := nats_bytes b.val
  have one : ∀ {fr i s r p}, Reads (host z.1).plan ((host z.1).env j) (g.σ.mem j)
      (inboxOf z.2.2.1 z.2.2.2 (keysOf G z.2.1) j (Rust.nats b.val) z.1 g) fr i s → r ∈ parties st →
      parts (host z.1).plan ((host z.1).tablesOf (g.σ.mem j)
        (inboxOf z.2.2.1 z.2.2.2 (keysOf G z.2.1) j (Rust.nats b.val) z.1 g)) fr i s r = some p →
      let a := cellAt z.2.2.1 z.2.2.2 (keysOf G z.2.1) z.1 g j (Rust.nats b.val) i s r
      let d := spotAt z.2.2.1 z.2.2.2 (keysOf G z.2.1) z.1 g j (Rust.nats b.val) (i, s)
      (a ∈ named z g (.round j b) ∧ shows G a (z.1.1.2.2 a) = some p.1) ∧ d ∈ spots z g (.round j b) ∧
      (∀ κ, p.2 κ = none ↔ r ∈ nodes (host z.1).plan (frameAt z.1 d) κ i) ∧
      ∀ x ∈ p.2 false, x.2 = restAt z.1 d (blindOf z d) r := fun {fr i s r p} h hr w => by
    obtain ⟨h1, h2, h3⟩ := reads_spec k hb h
    have h4 := frame_at k hb h
    refine ⟨⟨List.mem_flatMap.2 ⟨_, h3, List.mem_map_of_mem hr⟩, ?_⟩, List.mem_map_of_mem h3, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 w).2
      obtain ⟨ek, hk, rfl⟩ := Option.map_eq_some_iff.1 hx
      unfold shows cellAt
      dsimp only
      rw [(congrFun h1 _).symm.trans hk, Option.bind_some, if_pos (h2 _ ek hk).2]
      rfl
    · unfold restAt
      rw [← h4]
      exact parts_rest w
  obtain ⟨fr, i, s, r, a1, a2, a3⟩ := fresh_shows hp
  obtain ⟨fr', i', s', r', b1, b2, b3⟩ := fresh_shows hp'
  obtain ⟨⟨c1, c2⟩, c3, c4, c5⟩ := one a1 a2 a3
  obtain ⟨⟨d1, d2⟩, d3, d4, d5⟩ := one b1 b2 b3
  have e1 : p.1 = p'.1 := (congrArg Prod.fst e :)
  have e2 := fun κ => congrFun (congrArg Prod.snd e) κ
  by_cases same : (i, s) = (i', s')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    refine .inl ⟨_, c1, _, d1, fun w => ne ?_, ⟨rfl, rfl, rfl⟩, a2, b2, _, c2, d2.trans (congrArg some e1.symm)⟩
    obtain rfl : r = r' := congrArg (·.2.2.2) w
    rw [frame_at k hb a1] at a3
    rw [frame_at k hb b1] at b3
    exact Option.some.inj (a3.symm.trans b3)
  have both : ∀ κ, p.2 κ = none ↔ p'.2 κ = none := fun κ =>
    Option.map_eq_none_iff.symm.trans ((congrArg (· = none) (e2 κ)).to_iff.trans Option.map_eq_none_iff)
  have n1 : p.2 false ≠ none := fun w => ne (Prod.ext e1 (funext fun κ => by
    have : p.2 κ = none := by
      cases κ
      exacts [w, (c4 true).2 (nodes_mono ((c4 false).1 w))]
    rw [this, (both κ).1 this]))
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 n1
  obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.1 (mt (both false).2 n1)
  refine .inr ⟨_, c3, _, d3, fun w => same (congrArg (·.2) w), r, a2, r', b2, mt (c4 false).2 n1,
    mt (d4 false).2 (mt (both false).2 n1), (c5 x hx).symm.trans (Eq.trans ?_ (d5 x' hx'))⟩
  have := e2 false
  simp only [cutPart, hx, hx', Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
  exact this.2

/-- Some key passes the check, so the share δ is not negative. -/
theorem share_nonneg {δ : ℝ} (ok : Ok G) (hδ : Scattered G δ) : 0 ≤ δ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := (ok.2.2.2.2.2.2.1 _ (like_testing (T := fun _ => 0))).1.1
  obtain ⟨k, -, e⟩ := WP.spec_imp_exists (h1 (SessionTop.Proof.Outside.wideArr 0))
  rw [SessionTop.Proof.Outside.wide_wideArr] at e
  have l := ok.2.2.2.2.1.1 0
  have : ofBlock (toBlock 1568 (G.base.S.kemKey 0)) = G.base.S.kemKey 0 :=
    SessionTop.Proof.Machine.ofBlock_toBlock ((show Rust.nats k.val = G.base.S.kemKey 0 from e) ▸ nats_bytes _) l.1
  exact le_trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hδ (toBlock 1568 (G.base.S.kemKey 0)) none (by rw [this]; exact l.2))

theorem shows_few {δ : ℝ} (hδ : Scattered G δ) (a x) : #{v | shows G a v = some x} ≤ ⌊δ * Fintype.card Key⌋₊ := by
  unfold shows
  rcases a.1.2 a.2.2.2 with _ | ek
  · simp
  by_cases v : G.base.S.kemValid (ofBlock ek)
  · simp only [Option.bind_some, if_pos v, Option.some.injEq]
    refine Nat.le_floor ((div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)).1 ?_)
    refine le_of_eq_of_le ?_ (hδ ek x v)
    exact congrArg (fun s : Finset Key => (#s : ℝ) / Fintype.card Key) (filter_same fun _ _ => Iff.rfl)
  · simp [v]

instance : Nontrivial Key := ⟨0, fun _ => 1, fun e => by cases congrFun e 0⟩
instance : Fintype (Cell st) := .ofFinite _
instance : Fintype (Spot st) := .ofFinite _

theorem card_parties : #(parties st).toFinset ≤ st.n.val := (List.toFinset_card_le _).trans parties_length.le
theorem siblings_sparse {δ : ℝ} (hδ : Scattered G δ) (W : ℕ) :
    Sparse (Siblings G) W (st.n.val * ⌊δ * Fintype.card Key⌋₊) := by
  refine ⟨fun a u b w ⟨⟨e1, e2, e3⟩, h1, h2, x, h3, h4⟩ => ⟨⟨e1.symm, e2.symm, e3.symm⟩, h2, h1, x, h4, h3⟩,
    fun L h₀ a _ => ?_⟩
  refine (card_cover (parties st).toFinset (fun r u => ∃ x, shows G a u = some x ∧
    shows G (a.1, a.2.1, a.2.2.1, r) (h₀ (a.1, a.2.1, a.2.2.1, r)) = some x)
    (fun u hu => ?_) fun r => ?_).trans (Nat.mul_le_mul_right _ card_parties)
  · obtain ⟨b, -, ⟨e1, e2, e3⟩, -, h2, w⟩ := hu
    refine ⟨b.2.2.2, List.mem_toFinset.2 h2, ?_⟩
    rw [e1, e2, e3]
    exact w
  · rcases shows G (a.1, a.2.1, a.2.2.1, r) (h₀ (a.1, a.2.1, a.2.2.1, r)) with _ | x
    · exact ⟨∅, Nat.zero_le _, fun _ ⟨_, _, w⟩ => nomatch w⟩
    · exact few_fit (shows_few hδ a x) fun _ ⟨_, h1, h2⟩ => h1.trans h2.symm
theorem restAt_inj {a : Spot st} {w w' r} (hr : r ∉ nodes (host y).plan (frameAt y a) false a.2.1)
    (h : restAt y a w r = restAt y a w' r) : w = w' :=
  restOf_inj (H := (host y).tables a.1.1 a.1.2) (s := a.2.2) (bl' := fun _ _ _ => w) (bl := fun _ _ _ => w') hr h
attribute [local irreducible] restAt frameAt in
theorem alike_sparse (W : ℕ) : Sparse (Alike z) W (W * st.n.val * st.n.val) := by
  refine ⟨fun a w b w' ⟨r, h1, r', h2, h3, h4, e⟩ => ⟨r', h2, r, h1, h4, h3, e.symm⟩, fun L h₀ a hL => ?_⟩
  refine (card_cover ((L.toFinset ×ˢ (parties st).toFinset) ×ˢ (parties st).toFinset)
    (fun d w => d.2 ∉ nodes (host z.1).plan (frameAt z.1 a) false a.2.1 ∧
      restAt z.1 a w d.2 = restAt z.1 d.1.1 (h₀ d.1.1) d.1.2)
    (fun w ⟨b, hb, r, h1, r', h2, h3, _, e⟩ => ⟨((b, r'), r), mem_product.2 ⟨mem_product.2
      ⟨List.mem_toFinset.2 hb, List.mem_toFinset.2 h2⟩, List.mem_toFinset.2 h1⟩, h3, e⟩)
    fun d => one_fits fun w w' hw hw' => restAt_inj hw.1 (hw.2.trans hw'.2.symm)).trans ?_
  rw [mul_one, card_product, card_product]
  exact Nat.mul_le_mul (Nat.mul_le_mul ((List.toFinset_card_le _).trans (by omega)) card_parties) card_parties

/-- The birthday bound in the machine's game, for one of its tables. -/
theorem near_bound {α I D : Type} [Fintype I] [Fintype D] [Nontrivial D] (set : CDraws G → (I → D) → CDraws G)
    (get : CDraws G → I → D) (names : CDraws G → Ghost G → CCall G → List I) (Meet : CDraws G → I → D → I → D → Prop)
    {𝒜 : Adversary G α} {q c n b M : ℕ} (hc : Counted 𝒜 q c n) (h1 : ∀ z u u', set (set z u) u' = set z u')
    (h2 : ∀ z u, get (set z u) = u) (h3 : ∀ z, set z (get z) = z) (h4 : ∀ z u, names (set z u) = names z)
    (h5 : ∀ z u, Meet (set z u) = Meet z) (h6 : ∀ z g c, names z (strip g) c = names z g c)
    (hl : ∀ z g c, (names z g c).length ≤ 1 + if (c matches .round ..) then b else 0)
    (hp : ∀ z u u' g c, Kept g → (∀ a ∈ names z g c, u' a = u a) → play (set z u') g c = play (set z u) g c)
    (hM : ∀ z, Sparse (Meet z) (1 * q + b * c) M) :
    (Tree.prob (fun (z : CDraws G) cs c => mReply z (gOn z cs) c) 𝒜 fun _ z cs =>
      ∃ c ys, c :: ys <:+ cs ∧ Near (Meet z) (get z) (names z (gOn z ys) c)).toReal ≤
        (q + b * c) * M / Fintype.card D := by
  have k := average set get (fun z u => (h1 ..).trans (h3 z)) h2
    (fun z => Tree.val (fun cs c => (play (set z (get z))
        (state (fun u => play (set z u)) { σ := .start G.first } (get z) cs) c).1)
      (fun _ cs => if Near (Meet z) (get z)
        (seen (fun u => play (set z u)) (fun _ => names z) { σ := .start G.first } (get z) cs) then 1 else 0)
      𝒜 []) _ fun z => by
      simp only [h1, h2, h4, h5]
      exact birthday (Meet z) _ M (hM z) (fun u => play (set z u)) (fun _ => names z) { σ := .start G.first } Kept
        nofun (fun _ _ c k => kept_next k c) (· matches .round ..) 1 b (fun g c k =>
          (Dec.cells (L := fun _ => names z g c) (fun _ _ _ _ => rfl) fun _ _ => hl z g c).of fun u _ u' _ w =>
            Prod.ext (hp z u u' g c k fun a x => (Prod.mk.inj (List.map_inj_left.1 w a x)).2) w)
        𝒜 q c hc.1 hc.2.1 (calls_none _) le_rfl
  unfold Tree.prob
  refine (ENNReal.toReal_mono ?_ (ENNReal.div_le_of_le_mul ((Finset.sum_le_sum fun z _ => ?_).trans k))).trans ?_
  · exact ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))
      (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  · have st' : ∀ cs, state (fun u => play (set z u)) { σ := .start G.first } (get z) cs = strip (gOn z cs) :=
      fun cs => (state_eq (set z) id (get z) cs).trans (by rw [id, h3])
    simp only [st', h3]
    rw [show (fun cs c => (play z (strip (gOn z cs)) c).1) = fun cs c => mReply z (gOn z cs) c
      from funext₂ fun _ _ => reply_strip]
    refine Tree.val_mono _ (fun _ cs => ?_) _ _
    split
    · rename_i w
      obtain ⟨c, ys, hs, w⟩ := w
      rw [if_pos ((w.mono fun a x => List.mem_append_left _ (by rw [st', h6]; exact x)).mono (seen_mono _ _ _ _ hs))]
    · exact zero_le
  · rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    push_cast
    rw [one_mul]
end Twins

open Twins Refine.Seed.SessionTop.Proof.Cells _root_.Seed in
/-- In the game that the machine answers, such a round comes with a chance of twins at most. -/
theorem twins_bound {α : Type} {δ : ℝ} (ok : Ok G) (hδ : Scattered G δ) {𝒜 : Adversary G α} {q c D : ℕ}
    (hc : Counted 𝒜 q c D) :
    (_root_.Seed.Tree.prob (fun (z : CDraws G) cs c => mReply z (gOn z cs) c) 𝒜 fun _ z cs => Twinned z cs).toReal ≤
      twins st.n.val q c δ := by
  have hn : 1 ≤ st.n.val := by have := ok.2.1.1; omega
  have a := near_bound put (fun z => z.1.1.2.2) named (fun _ => Siblings G) hc (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => named_put) (fun _ _ => rfl) (fun _ _ c => by cases c <;> rfl) (fun _ _ _ => named_length hn)
    (fun _ _ _ _ _ => play_eq) fun _ => siblings_sparse hδ _
  have b := near_bound putB blindOf spots Alike hc (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => spots_put) (fun _ _ => alike_put) (fun _ _ _ => spots_strip)
    (fun _ _ _ => spots_length hn) (fun _ _ _ _ _ => playB_eq) fun _ => alike_sparse _
  refine (ENNReal.toReal_mono (Tree.prob_ne_top _ _ _) (Tree.prob_mono _ _ fun _ z cs ⟨c, ys, hs, _, _, h⟩ =>
    (twin_near (kept_after ys) h).imp (⟨c, ys, hs, ·⟩) (⟨c, ys, hs, ·⟩))).trans
    ((_root_.Seed.Session.Real.toReal_or ..).trans (add_le_add (a.trans ?_) (b.trans (le_of_eq ?_))))
  · have d := share_nonneg ok hδ
    have pos : (0 : ℝ) < Fintype.card Key := Nat.cast_pos.2 Fintype.card_pos
    push_cast
    rw [← mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ pos).2 (Nat.floor_le (mul_nonneg d pos.le)))
      (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))) (Nat.cast_nonneg _))
  · rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    ring

end Refine.Seed.BatchTop.Proof
