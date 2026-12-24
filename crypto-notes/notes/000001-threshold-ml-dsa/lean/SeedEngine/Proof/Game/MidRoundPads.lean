import SeedEngine.Proof.Game.MidStruct
import SeedEngine.Proof.Pads
import Pingo.Engine.Proof.Shift
/-! The padded terms of a round, given the logs. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}
variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

namespace Pads

theorem tbl_src (hs : Base X m Γ) {k : G.Program → G.Table} (hk : m.1.known = some k) (u : G.Table) {P : G.Program} :
    (tbl m u P).src = m.2.1.F.streams P := by
  funext rid U
  have := hs.known.1
  simp only [tbl, hk, Option.getD_some, Table.mix, glue, Func.streams, this, Option.map_some, pick]
  split_ifs <;> simp

theorem tbl_side (hs : Base X m Γ) {k : G.Program → G.Table} (hk : m.1.known = some k) (u : G.Table) {P : G.Program} :
    (tbl m u P).side = (m.2.1.streams P).2 := by
  funext rid U
  have := hs.known.2
  simp only [tbl, hk, Option.getD_some, Table.mix, glue, Vault.streams, this, Option.map_some, pick]
  split_ifs <;> simp

theorem tbl_pad {k : G.Program → G.Table} (hk : m.1.known = some k) (u : G.Table) (r g a) {P : G.Program} :
    (tbl m u P).pad r g a = if Quiet a then u.pad r g a else (k P).pad r g a := by
  simp only [tbl, hk, Option.getD_some, Table.mix, glue]

theorem tbl_cover {k : G.Program → G.Table} (hk : m.1.known = some k) (u : G.Table) (r g B) {P : G.Program} :
    (tbl m u P).cover r g B = if Disjoint B G.corrupt then u.cover r g B else (k P).cover r g B := by
  simp only [tbl, hk, Option.getD_some, Table.mix, glue]

theorem world_eq (hs : Base X m Γ) (hk : m.1.known.isSome) (L : G.Live) (u u' : G.Table) {P : G.Program} :
    L.world (tbl m u P) = L.world (tbl m u' P) := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
  simp only [Live.world, tbl_src hs hk, tbl_side hs hk]

theorem upto_len (v : G.View) : v.upto v.len = v := by simp [View.upto, View.len]
theorem len_upto (v : G.View) {r : ℕ} (hr : r ≤ v.len) : (v.upto r).len = r := by
  simp only [View.upto, View.len, List.length_take] at *; omega

theorem owner_none {P : G.Program} {y : G.Spot} (hj : j ∈ P.senders y) : P.owner y = none := by
  cases y with
  | prog p => simp only [Program.senders, Program.owner] at *; split at hj <;> simp_all
  | _ => simp_all [Program.senders, Program.owner]

/-- The run serves the place in the round after its view. -/
def Served (i : G.H) (h : Past G) (y : G.Spot) : Prop := h.P.when y = h.v.len + 1 ∧ i ∈ h.P.senders y

/-- Its message is fixed by the earlier ones. -/
def Ends (m : Mid G) (i : G.H) (h : Past G) (y : G.Spot) : Prop :=
  h.P.when y = h.v.len + 1 ∧ i ∈ h.P.senders y ∧ if y.IsBundle then
    #(h.P.preparers \ G.corrupt) ≤ #(h.P.earlier (m.1.sent (h.v.len + 1) h.v.now)) + Fintype.card G.σ
  else Others (h.P.senders y) i (m.1.sent (h.v.len + 1) h.v.now)

/-- The place has pads, and the message does not complete it. -/
def Waits (m : Mid G) (i : G.H) (h : Past G) (y : G.Spot) : Prop := (Served i h y ∧ ¬ Ends m i h y) ∧ ¬ y.IsBundle

theorem exists_idle {y : G.Spot} (hy : Waits m i h y) :
    ∃ l ∈ (h.P.senders y \ G.corrupt).erase i, m.1.sent (h.v.len + 1) h.v.now l = none := by
  by_contra c
  push Not at c
  exact hy.1.2 ⟨hy.1.1.1, hy.1.1.2, by rw [if_neg hy.2]; exact fun l hl => Option.isSome_iff_ne_none.2 (c l hl)⟩

/-- An honest sender that has not sent under the label. -/
def idle (m : Mid G) (i : G.H) (h : Past G) (y : G.Spot) : G.H :=
  if hy : Waits m i h y then (exists_idle hy).choose else i

theorem idle_spec {y : G.Spot} (hy : Waits m i h y) :
    idle m i h y ∈ (h.P.senders y \ G.corrupt).erase i ∧ m.1.sent (h.v.len + 1) h.v.now (idle m i h y) = none := by
  rw [idle, dif_pos hy]; exact (exists_idle hy).choose_spec

/-- The change of pads that adds `δ` to the padded terms that do not complete. -/
def bump (m : Mid G) (i : G.H) (h : Past G) (δ : G.Msg) : ZMod (2 ^ 16) → G.Dg → Sym2 G.H → G.Msg := fun r g a y =>
  if r = ((h.v.len + 1 : ℕ) : ZMod (2 ^ 16)) ∧ g = h.v.now ∧ Waits m i h y ∧ a = s(i, idle m i h y) then
    signed i (idle m i h y) (δ y) else 0

/-- The cover of `j` for the values `w` of the keys. -/
abbrev coverOf (P : G.Program) (b : G.Bundle) (w : Finset G.H → (G.carrier b).T) (j : G.H) : (G.carrier b).T :=
  (G.carrier b).slots.cover P.preparers {B ∈ G.family | B ⊆ P.preparers} w j

/-- Values of hidden keys that move the cover of `i` by one and no earlier message. -/
def Alone (m : Mid G) (i : G.H) (h : Past G) (b : G.Bundle) (d : Finset G.H → (G.carrier b).T) : Prop :=
  (∀ B, ¬ Disjoint B G.corrupt → d B = 0) ∧ coverOf h.P b d i = 1 ∧
    ∀ l ∈ h.P.earlier (m.1.sent (h.v.len + 1) h.v.now), coverOf h.P b d l = 0

def alone (m : Mid G) (i : G.H) (h : Past G) (b : G.Bundle) : Finset G.H → (G.carrier b).T :=
  if k : ∃ d, Alone m i h b d then k.choose else 0

theorem alone_known {b : G.Bundle} {B : Finset G.H} (hB : ¬ Disjoint B G.corrupt) : alone m i h b B = 0 := by
  unfold alone; split_ifs with k
  exacts [k.choose_spec.1 B hB, rfl]

theorem alone_earlier {b : G.Bundle} (hj : j ∈ h.P.earlier (m.1.sent (h.v.len + 1) h.v.now)) :
    coverOf h.P b (alone m i h b) j = 0 := by
  unfold alone; split_ifs with k
  exacts [k.choose_spec.2.2 j hj, Cover.cover_zero _ _]

theorem coverOf_mul (P : G.Program) (b : G.Bundle) (c : (G.carrier b).T) (d : Finset G.H → (G.carrier b).T) (j : G.H) :
    coverOf P b (fun B => c * d B) j = c * coverOf P b d j := by simp only [Slots.cover, mul_sum, mul_assoc]

/-- The change of covers that adds `δ` to the messages at bundles that are still free. -/
def lift (m : Mid G) (i : G.H) (h : Past G) (δ : G.Msg) :
    ZMod (2 ^ 16) → G.Dg → Finset G.H → (b : G.Bundle) → (G.carrier b).T := fun r g B b =>
  (if r = ((h.v.len + 1 : ℕ) : ZMod (2 ^ 16)) ∧ g = h.v.now ∧ Served i h (.bundle b) ∧ ¬ Ends m i h (.bundle b) then
    (δ (.bundle b) : (G.carrier b).T) else 0) * alone m i h b B

def shift (m : Mid G) (i : G.H) (h : Past G) (δ : G.Msg) : G.Table ≃ G.Table where
  toFun u := { u with pad := u.pad + bump m i h δ, cover := u.cover + lift m i h δ }
  invFun u := { u with pad := u.pad - bump m i h δ, cover := u.cover - lift m i h δ }
  left_inv u := by simp
  right_inv u := by simp

/-- What the shift adds to the pads or the cover of `j`. -/
def change (m : Mid G) (i : G.H) (h : Past G) (δ : G.Msg) (P : G.Program) (v : G.View) (j : G.H) : G.Msg
  | .bundle b => coverOf P b (lift m i h δ (v.len + 1 : ℕ) v.now · b) j
  | y => ∑ l ∈ (P.senders y \ G.corrupt).erase j, signed j l (bump m i h δ (v.len + 1 : ℕ) v.now s(j, l) y)

theorem change_plain {y : G.Spot} (nb : ¬ y.IsBundle) (δ : G.Msg) (P : G.Program) (v : G.View) (j : G.H) :
    change m i h δ P v j y =
      ∑ l ∈ (P.senders y \ G.corrupt).erase j, signed j l (bump m i h δ (v.len + 1 : ℕ) v.now s(j, l) y) := by
  cases y with
  | bundle b => exact absurd ⟨b, rfl⟩ nb
  | _ => rfl

theorem padding_shift {k : G.Program → G.Table} (hk : m.1.known = some k) (δ : G.Msg) (u : G.Table) (P : G.Program) (v : G.View)
    (j : G.H) (hj : j ∉ G.corrupt) (y : G.Spot) {Q : G.Program} : padding P (tbl m (shift m i h δ u) Q) v j (fun _ => True) y =
      padding P (tbl m u Q) v j (fun _ => True) y + change m i h δ P v j y := by
  by_cases nb : y.IsBundle
  · obtain ⟨b, rfl⟩ := nb
    rw [Pack.padding_bundle, Pack.padding_bundle]
    refine Eq.trans (congrArg (coverOf P b · j) (funext fun B => ?_)) (Cover.cover_add _ _ _ _)
    simp only [tbl_cover hk, Pi.add_apply]
    split_ifs with c
    · rfl
    · simp only [lift, alone_known c, mul_zero, add_zero]
  have e : (P.senders y \ G.corrupt).erase j = ((P.senders y).erase j).filter (· ∉ G.corrupt) := by
    ext l; simp only [mem_erase, mem_sdiff, mem_filter]; tauto
  simp only [Pack.padding_plain nb, change_plain nb, filter_true, e, sum_filter, ← sum_add_distrib, tbl_pad hk]
  refine sum_congr rfl fun l _ => ?_
  have q : Quiet s(j, l) ↔ l ∉ G.corrupt := by simp [Quiet, hj]
  by_cases c : l ∈ G.corrupt
  · simp [q, c]
  · simp [q, c, shift, Pad.signed_add]

theorem padded_shift (hs : Base X m Γ) {k : G.Program → G.Table} (hk : m.1.known = some k) (δ : G.Msg) (u : G.Table) (L : G.Live)
    (j : G.H) (hj : j ∉ G.corrupt) (e : G.Entry) (y : G.Spot) {P : G.Program} :
    L.padded (tbl m (shift m i h δ u) P) j e y = L.padded (tbl m u P) j e y +
      if L.req.prog.when y = L.view.len + 1 ∧ j ∈ L.req.prog.senders y then change m i h δ L.req.prog L.view j y else 0 := by
  simp only [Live.padded, padding_shift hk δ u _ _ j hj, world_eq hs (by simp [hk]) L (shift m i h δ u) u]
  split_ifs
  · abel
  · simp

/-- What an honest party that has sent under the label holds. -/
theorem sender (hX : X.Ok M) (hs : Inv X M m Γ (some (i, n))) (hh : Γ.hist i n = some h) {r : ℕ}
    (hh' : Γ.hist j n' = some h') (h1 : 1 ≤ r) (hr : r ≤ h'.sent) (e : h'.label r = h.v.now) :
    j ≠ i ∧ r = h.v.len + 1 ∧ h'.L.req = h.L.req ∧ (h'.on r).view = h.v ∧ h'.rid = h.rid := by
  obtain ⟨B, T, -, -, ro⟩ := hs.run _ _ _ hh
  obtain ⟨B', T', -, -, ro'⟩ := hs.run _ _ _ hh'
  have c := ro.count
  rw [if_pos rfl] at c
  have c' := ro'.count
  have le : h'.sent ≤ h'.v.len + 1 := by split_ifs at c' <;> omega
  obtain ⟨-, e1, e2, e3⟩ := hs.same_label hX hh' hh (r := r - 1) (r' := h.v.len) (by omega) le_rfl (by rw [upto_len]; exact e)
  rw [upto_len] at e3
  have rid : h'.rid = h.rid := (congrArg View.rid e3 :)
  refine ⟨fun ji => ?_, by omega, e1, e3, rid⟩
  subst ji
  obtain ⟨-, rfl⟩ := hs.same_run hX hh' hh rid
  omega

theorem moves (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ (some (i, n))) (hh : Γ.hist i n = some h) (δ : G.Msg) (u : G.Table)
    (e : G.Entry) (y : G.Spot) : h.L.padded (tbl m (shift m i h δ u) h.P) i e y =
      h.L.padded (tbl m u h.P) i e y + if Served i h y ∧ ¬ Ends m i h y then δ y else 0 := by
  obtain ⟨B, T, -, -, ro⟩ := hs.run _ _ _ hh
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 ro.honest.2.1
  rw [padded_shift hs.base hk δ u _ i ro.honest.1]
  congr 1
  by_cases nb : y.IsBundle
  · obtain ⟨b, rfl⟩ := nb
    by_cases c : Served i h (.bundle b) ∧ ¬ Ends m i h (.bundle b)
    · have c1 : h.L.req.prog.when (.bundle b) = h.L.view.len + 1 ∧ i ∈ h.L.req.prog.senders (.bundle b) := c.1
      have one : ∃ d, Alone m i h b d := by
        refine Pack.cover_unit ok (Pack.spare_of_when (hX.good _ _ ro.name.1).1.shape (b := b) (by rw [c1.1]; omega))
          (Pack.earlier_sub _) (mem_sdiff.2 ⟨c1.2, ro.honest.1⟩) (fun a => ?_) (not_le.1 fun a => c.2 ⟨c1.1, c1.2, ?_⟩) b
        · obtain ⟨n', h', a, -, c1, c2, -, c4⟩ := (hs.sent _ _ _).1 (Pack.mem_earlier.1 a).2
          exact (sender hX hs hh a c1 c2 c4.symm).1 rfl
        · rw [if_pos ⟨b, rfl⟩]; exact a
      rw [if_pos c1, if_pos c]
      refine (coverOf_mul _ _ _ _ _).trans ?_
      rw [if_pos ⟨rfl, rfl, c⟩, alone, dif_pos one, one.choose_spec.2.1, mul_one]
    · rw [if_neg c]
      split_ifs
      · refine (coverOf_mul _ _ _ _ _).trans ?_
        rw [if_neg fun a => c a.2.2, zero_mul]
      · rfl
  rw [change_plain nb]
  by_cases c : Served i h y ∧ ¬ Ends m i h y
  · have c1 : h.L.req.prog.when y = h.L.view.len + 1 ∧ i ∈ h.L.req.prog.senders y := c.1
    have w : Waits m i h y := ⟨c, nb⟩
    rw [if_pos c1, if_pos c, sum_eq_single_of_mem _ (idle_spec w).1 fun l hl ne => ?_]
    · simp [bump, w, Pad.signed_signed]
    · have : s(i, l) ≠ s(i, idle m i h y) := by simp [ne, (mem_erase.1 (idle_spec w).1).1.symm]
      simp [bump, this, Pad.signed_zero]
  · rw [if_neg c]
    have w : ¬ Waits m i h y := fun w => c w.1
    split_ifs
    · exact sum_eq_zero fun l _ => by simp [bump, w, Pad.signed_zero]
    · rfl

theorem keeps (hX : X.Ok M) (hs : Inv X M m Γ (some (i, n))) (hh : Γ.hist i n = some h) (hp : i ∈ h.P.preparers)
    (lt : h.v.len < h.P.last) (δ : G.Msg) (u : G.Table) : Matches X m Γ (shift m i h δ u) ↔ Matches X m Γ u := by
  obtain ⟨B, T, -, -, ro⟩ := hs.run _ _ _ hh
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 ro.honest.2.1
  refine forall_congr' fun j => forall_congr' fun n' => forall_congr' fun h' => forall_congr' fun hh' => ?_
  obtain ⟨B', T', -, -, ro'⟩ := hs.run _ _ _ hh'
  have jn : (tbl m (shift m i h δ u) h'.P).join = (tbl m u h'.P).join := by simp only [tbl, hk, Option.getD_some]; rfl
  refine and_congr (by rw [jn]) (and_congr ?_ ?_)
  · refine forall_congr' fun hp' => forall_congr' fun B'' => forall_congr' fun _ => forall_congr' fun y => forall_congr' fun e =>
      forall_congr' fun h0 => forall_congr' fun hle => forall_congr' fun hj => forall_congr' fun _ => ?_
    have c' := ro'.count
    have le : h'.sent ≤ h'.v.len + 1 := by split_ifs at c' <;> omega
    have len : (h'.on (h'.P.when y)).view.len = h'.P.when y - 1 := len_upto _ (by omega)
    rw [padded_shift hs.base hk δ u _ j ro'.honest.1]
    suffices z : change m i h δ (h'.on (h'.P.when y)).req.prog (h'.on (h'.P.when y)).view j y = 0 by
      simp only [z, ite_self, add_zero]
    have sent : (h'.on (h'.P.when y)).view.now = h.v.now → h'.L.req = h.L.req ∧ (m.1.sent (h.v.len + 1) h.v.now j).isSome :=
      fun e1 => by
        obtain ⟨-, er, rq, -⟩ := sender hX hs hh hh' (by omega) hle e1
        have l' : h.v.len + 1 ≤ h'.P.last := by show _ ≤ h'.L.req.prog.last; rw [rq]; exact lt
        exact ⟨rq, (hs.sent (h.v.len + 1) h.v.now j).2 ⟨n', h', hh', hp', by omega, er ▸ hle, l', er ▸ e1.symm⟩⟩
    by_cases nb : y.IsBundle
    · obtain ⟨b, rfl⟩ := nb
      refine (coverOf_mul _ _ _ _ _).trans ?_
      split_ifs with a
      · obtain ⟨rq, s⟩ := sent a.2.1
        have eP : h'.P = h.P := congrArg (·.prog) rq
        show _ * coverOf h'.P b _ j = 0
        rw [eP, alone_earlier (Pack.mem_earlier.2 ⟨mem_sdiff.2 ⟨eP ▸ hp', ro'.honest.1⟩, s⟩), mul_zero]
      · exact zero_mul _
    rw [change_plain nb]
    refine sum_eq_zero fun l _ => (congrArg _ ?_).trans (Pad.signed_zero _ _)
    refine if_neg fun ⟨_, e1, c, e2⟩ => ?_
    obtain ⟨ne, -⟩ := sender hX hs hh hh' (by omega) hle e1
    have : j = idle m i h y := by
      rcases Sym2.eq_iff.1 e2 with ⟨a, _⟩ | ⟨a, _⟩
      exacts [absurd a ne, a]
    have s := (sent e1).2
    rw [this, (idle_spec c).2] at s; simp at s
  · have b1 : (tbl m (shift m i h δ u) h'.P).blind = (tbl m u h'.P).blind := by simp only [tbl, hk, Option.getD_some]; rfl
    have b2 : (tbl m (shift m i h δ u) h'.P).verdict = (tbl m u h'.P).verdict := by
      simp only [tbl, hk, Option.getD_some]; rfl
    have : ∀ w, h'.L.toward X (tbl m (shift m i h δ u) h'.P) w j = h'.L.toward X (tbl m u h'.P) w j := fun w => by
      unfold Live.toward
      rw [world_eq hs.base ro.honest.2.1 h'.L (shift m i h δ u) u, b1, b2]
    simp only [this]

/-- The private part of a padded term. -/
def priv (P : G.Program) (j : G.H) (o : G.Own) (e : G.Replies) (y : G.Entry) : G.Msg
  | .prog p => P.privately j o e y p
  | _ => 0

theorem padded_eq (L : G.Live) (t : G.Table) (e : G.Entry) {y : G.Spot}
    (hy : L.req.prog.when y = L.view.len + 1 ∧ j ∈ L.req.prog.senders y) : L.padded t j e y =
      L.req.prog.term (some j) (L.world t) L.view.seen y + padding L.req.prog t L.view j (fun _ => True) y +
        priv L.req.prog j (L.req.prog.own j (L.world t).toHand L.priv) (L.req.prog.replies L.view.seen) e y := by
  cases y <;> (unfold Live.padded; exact if_pos hy)

theorem padding_split {k : G.Program → G.Table} (hk : m.1.known = some k) (u : G.Table) (P : G.Program) (v : G.View)
    (hj : j ∉ G.corrupt) {y : G.Spot} (nb : ¬ y.IsBundle) :
    padding P (tbl m u P) v j (fun _ => True) y = padding P (m.1.table P) v j (· ∈ G.corrupt) y +
      ∑ l ∈ (P.senders y \ G.corrupt).erase j, signed j l (u.pad (v.len + 1 : ℕ) v.now s(j, l) y) := by
  have e : (P.senders y \ G.corrupt).erase j = ((P.senders y).erase j).filter (· ∉ G.corrupt) := by
    ext l; simp only [mem_erase, mem_sdiff, mem_filter]; tauto
  simp only [Pack.padding_plain nb, filter_true, e, sum_filter, ← sum_add_distrib, tbl_pad hk, Sim.table, hk, Option.getD_some]
  refine sum_congr rfl fun l _ => ?_
  have q : Quiet s(j, l) ↔ l ∉ G.corrupt := by simp [Quiet, hj]
  by_cases c : l ∈ G.corrupt <;> simp [q, c]

/-- The logged private term. -/
def logged (B : G.Record) (l : G.H) : G.Msg
  | .prog p => ((B.terms p l).map Prod.fst).getD 0
  | _ => 0

/-- The value that a completing padded term takes. -/
def closing (m : Mid G) (i : G.H) (h : Past G) (B : G.Record) (T : G.Track) (e : G.Entry) : G.Msg := fun y =>
  if y.IsBundle then h.P.packed T (m.1.table h.P) (fun j => if j ∈ G.corrupt then m.2.1.F.store.at (some j) else 0) h.v
    (m.1.sent (h.v.len + 1) h.v.now) (fun p => h.P.term none (m.2.1.world h.rid B) h.v.seen (.prog p)) i 0 y else
  h.P.term none (m.2.1.world h.rid B) h.v.seen y +
    h.P.offset T (m.1.table h.P) (fun j => if j ∈ G.corrupt then m.2.1.F.store.at (some j) else 0) h.v y +
    (priv h.P i (h.P.own i (m.2.1.world h.rid B).toHand h.L.priv) (h.P.replies h.v.seen) e y +
      ∑ l ∈ (h.P.senders y \ G.corrupt).erase i, logged B l y) -
    ∑ l ∈ (h.P.senders y \ G.corrupt).erase i, uncut h.P B (msg m.1 (h.v.len + 1) h.v.now l) l y

/-- The private part of a logged term. -/
theorem priv_logged (hX : X.Ok M) (hs : Inv X M m Γ pend) (hh : Γ.hist j n = some h) (hp : j ∈ h.P.preparers)
    (hB : m.2.1.F.records h.rid = some B) {y : G.Spot} (h0 : h.P.when y ≠ 0) (hle : h.P.when y ≤ h.sent)
    (hj : j ∈ h.P.senders y) {e : G.Entry} (he : h.entry (h.P.when y) = some e) :
    priv h.P j (h.P.own j (m.2.1.world h.rid B).toHand h.L.priv) (h.P.replies (h.on (h.P.when y)).view.seen) e y =
      logged B j y := by
  obtain ⟨B', T, hB', hT, ro⟩ := hs.run _ _ _ hh
  obtain rfl : B' = B := Option.some.inj (hB'.symm.trans hB)
  cases y with
  | prog p =>
    have w := when_prog h0
    by_cases c : h.P.IsSum (.prog p)
    · have := ro.terms hp p c hj
      rw [if_pos (w ▸ hle)] at this
      obtain ⟨y, d, e1, e2, -⟩ := this
      rw [w] at he ⊢
      obtain rfl : y = e := Option.some.inj (e1.symm.trans he)
      simp only [e2, priv, logged, Option.map_some, Option.getD_some]
    · obtain ⟨T', -, no⟩ := hs.name _ _ hB
      have : B'.terms p j = none := by
        by_contra k
        have q := (no.quiet p j (Option.isSome_iff_ne_none.2 k)).2.2.2
        rw [ro.record.2.1] at q
        exact c q
      simp only [this, priv, logged, Option.map_none, Option.getD_none, Program.privately]
      split
      · exact absurd ⟨p, _, _, _, _, _, rfl, ‹_›⟩ c
      · rfl
  | _ => rfl

theorem fixed_plain (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ (some (i, n))) (hh : Γ.hist i n = some h)
    (hB : m.2.1.F.records h.rid = some B) (hT : m.1.tracks h.rid = some T) {u : G.Table} (hu : Matches X m Γ u) (e : G.Entry)
    {y : G.Spot} (hy : Ends m i h y) (nb : ¬ y.IsBundle) : h.L.padded (tbl m u h.P) i e y = closing m i h B T e y := by
  unfold Ends at hy
  rw [if_neg nb] at hy
  obtain ⟨B', T', hB', hT', ro⟩ := hs.run _ _ _ hh
  obtain rfl : B' = B := Option.some.inj (hB'.symm.trans hB)
  obtain rfl : T' = T := Option.some.inj (hT'.symm.trans hT)
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 ro.honest.2.1
  have rq : B'.req.prog = h.P := by rw [ro.record.2.1]
  have ex : ∀ l, ∃ h' : Past G, l ∈ h.P.senders y \ G.corrupt → ∃ n', Γ.hist l n' = some h' ∧ h'.rid = h.rid ∧
      h'.L.req = h.L.req ∧ (l = i → h' = h) ∧ (l ≠ i → l ∈ h'.P.preparers ∧ h.v.len + 1 ≤ h'.sent ∧
        (h'.on (h.v.len + 1)).view = h.v) := fun l => by
    by_cases c : l ∈ (h.P.senders y \ G.corrupt).erase i
    · obtain ⟨n', h', a, b, c1, c2, -, c4⟩ := (hs.sent _ _ _).1 (hy.2.2 l c)
      obtain ⟨ne, -, r1, r2, r3⟩ := sender hX hs hh a c1 c2 c4.symm
      exact ⟨h', fun _ => ⟨n', a, r3, r1, fun e => absurd e ne, fun _ => ⟨b, c2, r2⟩⟩⟩
    · refine ⟨h, fun hl => ?_⟩
      have : l = i := by by_contra k; exact c (mem_erase.2 ⟨k, hl⟩)
      subst this
      exact ⟨n, hh, rfl, rfl, fun _ => rfl, fun k => absurd rfl k⟩
  choose H hH using ex
  let D : G.H → G.World := fun l => if l ∈ G.corrupt then
    T'.world (m.1.table h.P) h.rid (if l ∈ G.corrupt then m.2.1.F.store.at (some l) else 0) l else (H l).L.world (tbl m u h.P)
  obtain ⟨sp, la⟩ := hs.spread_of ok hX hB hT u D (h.P.senders y) fun l hl => by
    by_cases c : l ∈ G.corrupt
    · exact .inr ⟨ok.within c, m.2.1.F.store.at (some l), by rw [rq]; exact (if_pos c).trans (by rw [if_pos c]), fun _ _ _ => rfl⟩
    · obtain ⟨n', a, b, r, -⟩ := hH l (mem_sdiff.2 ⟨hl, c⟩)
      exact .inl ⟨n', _, a, b, by rw [show (H l).P = h.P from congrArg (·.prog) r]; exact if_neg c⟩
  rw [rq] at sp la
  have sh : h.P.Shape X := rq ▸ (hs.good hX hB).shape
  have h0 : h.P.when y ≠ 0 := by rw [hy.1]; omega
  have sum := sum_terms ok sh sp h0 (owner_none hy.2.1) nb (Pack.not_bundled_of_sender hy.2.1) subset_rfl (fun _ => la) h.v.seen
  have hi : i ∈ h.P.senders y \ G.corrupt := mem_sdiff.2 ⟨hy.2.1, ro.honest.1⟩
  have one : ∀ l ∈ h.P.senders y \ G.corrupt,
      (if l = i then h.L.padded (tbl m u h.P) i e y else uncut h.P B' (msg m.1 (h.v.len + 1) h.v.now l) l y) =
      h.P.term (some l) (D l) h.v.seen y + (padding h.P (m.1.table h.P) h.v l (· ∈ G.corrupt) y +
        ∑ l' ∈ (h.P.senders y \ G.corrupt).erase l, signed l l' (u.pad (h.v.len + 1 : ℕ) h.v.now s(l, l') y)) +
      if l = i then priv h.P i (h.P.own i (m.2.1.world h.rid B').toHand h.L.priv) (h.P.replies h.v.seen) e y
      else logged B' l y := fun l hl => by
    obtain ⟨n', a, b, c, d, d'⟩ := hH l hl
    obtain ⟨hl1, hl2⟩ := mem_sdiff.1 hl
    have eD : D l = (H l).L.world (tbl m u h.P) := if_neg hl2
    have ow := fun x => own_eq sp (j := l) hl1 x
    rw [eD] at ow ⊢
    split_ifs with li
    · subst li
      rw [d rfl] at ow ⊢
      rw [padded_eq _ _ _ ⟨hy.1, hl1⟩, padding_split hk u _ _ hl2 nb, ow]
    · obtain ⟨p1, p2, p3⟩ := d' li
      have eP : (H l).P = h.P := congrArg (·.prog) c
      have ew : (H l).P.when y = h.v.len + 1 := by rw [eP]; exact hy.1
      obtain ⟨B'', T'', hB'', -, ro'⟩ := hs.run _ _ _ a
      obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 (ro'.entries (h.v.len + 1) (by omega) p2)
      have hb : m.2.1.F.records (H l).rid = some B' := b ▸ hB
      have m1 := (hu l n' _ a).2.1 p1 B' hb y e' (by omega) (by omega) (eP ▸ hl1) (ew ▸ he')
      have m2 := priv_logged hX hs a p1 hb (y := y) (by omega) (by omega) (eP ▸ hl1) (ew ▸ he')
      have lab : (H l).label (h.v.len + 1) = h.v.now := congrArg View.now p3
      rw [ew, lab, eP] at m1
      rw [ew, p3, eP, b] at m2
      have wl : ((H l).on (h.v.len + 1)).world (tbl m u h.P) = (H l).L.world (tbl m u h.P) := rfl
      have rl : ((H l).on (h.v.len + 1)).req.prog = h.P := eP
      have pl : ((H l).on (h.v.len + 1)).priv = (H l).L.priv := rfl
      rw [m1, padded_eq _ _ _ (by rw [rl, p3]; exact ⟨hy.1, hl1⟩), wl, rl, pl, p3, padding_split hk u _ _ hl2 nb, ow, m2]
  have tot := sum_congr rfl one
  rw [← add_sum_erase _ _ hi, if_pos rfl, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    Pad.sum_signed _ fun a => u.pad (h.v.len + 1 : ℕ) h.v.now a y, add_zero, ← add_sum_erase _ (fun l => if l = i then _ else _) hi,
    if_pos rfl, sum_congr rfl fun l hl => if_neg (mem_erase.1 hl).1, sum_congr (s₁ := erase _ i) rfl fun l hl => if_neg (mem_erase.1 hl).1] at tot
  have split : ∑ l ∈ h.P.senders y \ G.corrupt, h.P.term (some l) (D l) h.v.seen y =
      h.P.term none (m.2.1.world h.rid B') h.v.seen y - ∑ l ∈ h.P.senders y ∩ G.corrupt, h.P.term (some l)
        (T'.world (m.1.table h.P) h.v.rid (if l ∈ G.corrupt then m.2.1.F.store.at (some l) else 0) l) h.v.seen y := by
    rw [← sum, ← sum_inter_add_sum_sdiff (h.P.senders y) G.corrupt, eq_sub_iff_add_eq, add_comm]
    congr 1
    exact sum_congr rfl fun l hl => by rw [show D l = _ from if_pos (mem_inter.1 hl).2]
  rw [closing, if_neg nb, Program.offset, eq_sub_iff_add_eq, tot, split]
  abel

/-- A message at a bundle after the first ones lies on the polynomial that slots, known points and earlier messages fix. -/
theorem fixed_bundle (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ (some (i, n))) (hh : Γ.hist i n = some h)
    (hB : m.2.1.F.records h.rid = some B) (hT : m.1.tracks h.rid = some T) {u : G.Table} (hu : Matches X m Γ u) (e : G.Entry)
    {b : G.Bundle} (hy : Ends m i h (.bundle b)) : h.L.padded (tbl m u h.P) i e (.bundle b) = closing m i h B T e (.bundle b) := by
  unfold Ends at hy
  rw [if_pos ⟨b, rfl⟩] at hy
  have ro := hs.runAt hh hB hT
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 ro.honest.2.1
  have rq : B.req.prog = h.P := by rw [ro.record.2.1]
  have ex : ∀ l, ∃ h' : Past G, (l = i → h' = h) ∧ (l ∈ h.P.earlier (m.1.sent (h.v.len + 1) h.v.now) → ∃ n',
      Γ.hist l n' = some h' ∧ h'.rid = h.rid ∧ h'.L.req = h.L.req ∧ h.v.len + 1 ≤ h'.sent ∧ (h'.on (h.v.len + 1)).view = h.v) :=
    fun l => by
      by_cases c : l ∈ h.P.earlier (m.1.sent (h.v.len + 1) h.v.now)
      · obtain ⟨n', h', a, -, c1, c2, -, c4⟩ := (hs.sent _ _ _).1 (Pack.mem_earlier.1 c).2
        obtain ⟨ne, -, r1, r2, r3⟩ := sender hX hs hh a c1 c2 c4.symm
        exact ⟨h', fun e => absurd e ne, fun _ => ⟨n', a, r3, r1, c2, r2⟩⟩
      · exact ⟨h, fun _ => rfl, fun a => absurd a c⟩
  choose H hi hH using ex
  let D : G.H → G.World := fun l => if l ∈ G.corrupt then
    T.world (m.1.table h.P) h.rid (if l ∈ G.corrupt then m.2.1.F.store.at (some l) else 0) l else (H l).L.world (tbl m u h.P)
  obtain ⟨sp, la⟩ := hs.spread_of ok hX hB hT u D {l | l ∈ G.corrupt ∨ l = i ∨ l ∈ h.P.earlier (m.1.sent (h.v.len + 1) h.v.now)}
    fun l hl => by
      by_cases c : l ∈ G.corrupt
      · exact .inr ⟨ok.within c, m.2.1.F.store.at (some l), by rw [rq]; exact (if_pos c).trans (by rw [if_pos c]),
          fun _ _ _ => rfl⟩
      · rcases hl.resolve_left c with a | a
        · exact .inl ⟨n, H l, by rw [hi l a, a]; exact hh, by rw [hi l a],
            by rw [show (H l).P = h.P from congrArg Past.P (hi l a)]; exact if_neg c⟩
        · obtain ⟨n', a, b, r, -⟩ := hH l a
          exact .inl ⟨n', _, a, b, by rw [show (H l).P = h.P from congrArg (·.prog) r]; exact if_neg c⟩
  rw [rq] at sp la
  have sh : h.P.Shape X := rq ▸ (hs.good hX hB).shape
  obtain ⟨g, deg, slot, pt⟩ := Pack.bundle_poly sh sp la (b := b) (by rw [hy.1]; omega) h.v.seen
    ((tbl m u h.P).cover (h.v.len + 1 : ℕ) h.v.now · b)
  have own := pt i (.inr (.inl rfl)) hy.2.1
  rw [show D i = _ from if_neg ro.honest.1, hi i rfl] at own
  rw [padded_eq _ _ _ ⟨hy.1, hy.2.1⟩, Pack.padding_bundle, closing, if_pos ⟨b, rfl⟩]
  simp only [Program.packed, if_neg (not_lt.2 hy.2.2)]
  refine ((add_zero _).trans own.symm).trans (lagrange_eval _ _ ?_ ?_ ?_ _).symm
  · rintro (a | a) - (c | c) - ne
    · exact (G.carrier b).slots.apart a c fun e => ne (e ▸ rfl)
    · exact (G.carrier b).slots.slot a c
    · exact ((G.carrier b).slots.slot c).symm a
    · exact (G.carrier b).pts.apart a c fun e => ne (e ▸ rfl)
  · have a := card_sdiff_add_card_inter h.P.preparers G.corrupt
    have c := hy.2.2
    rw [card_disjSum, card_univ, card_union_of_disjoint (disjoint_left.2 fun l a c =>
      (mem_sdiff.1 (Pack.earlier_sub _ c)).2 (mem_inter.1 a).2)]
    omega
  · rintro (s | l) hl
    · exact (slot s).symm
    · rw [Sum.elim_inr, Sum.elim_inr]
      split_ifs with c
      · have lp : l ∈ h.P.preparers := (mem_union.1 (inr_mem_disjSum.1 hl)).elim (fun a => (mem_inter.1 a).1)
          fun a => (mem_sdiff.1 (Pack.earlier_sub _ a)).1
        rw [pt l (.inl c) lp, show D l = _ from if_pos c, if_pos c]
        refine congrArg _ (sum_congr rfl fun A hA => ?_)
        have lA : l ∈ A := by simp only [mem_filter] at hA; exact hA.2
        dsimp only
        rw [tbl_cover hk, if_neg (not_disjoint_iff.2 ⟨l, lA, c⟩), Sim.table, hk, Option.getD_some]
      · have le := (mem_union.1 (inr_mem_disjSum.1 hl)).resolve_left fun a => c (mem_inter.1 a).2
        have lp := (mem_sdiff.1 (Pack.earlier_sub _ le)).1
        obtain ⟨n', a, r1, r2, p2, p3⟩ := hH l le
        have eP : (H l).P = h.P := congrArg (·.prog) r2
        have ew : (H l).P.when (.bundle b) = h.v.len + 1 := by rw [eP]; exact hy.1
        obtain ⟨B'', T'', -, -, ro'⟩ := hs.run _ _ _ a
        obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 (ro'.entries (h.v.len + 1) (by omega) p2)
        have m1 := (hu l n' _ a).2.1 (eP ▸ lp) B (r1 ▸ hB) (.bundle b) e' (by omega) (by omega) (eP ▸ lp) (ew ▸ he')
        have lab : (H l).label (h.v.len + 1) = h.v.now := congrArg View.now p3
        rw [ew, lab, eP] at m1
        have rl : ((H l).on (h.v.len + 1)).req.prog = h.P := eP
        have wl : ((H l).on (h.v.len + 1)).world (tbl m u h.P) = (H l).L.world (tbl m u h.P) := rfl
        rw [padded_eq _ _ _ (by rw [rl, p3]; exact ⟨hy.1, lp⟩), wl, rl, p3, Pack.padding_bundle] at m1
        rw [pt l (.inr (.inr le)) lp, show D l = _ from if_neg c]
        refine Eq.trans ?_ (m1.trans (add_zero _))
        simp only [uncut, msg]
        cases m.1.sent (h.v.len + 1) h.v.now l <;> rfl

theorem fixed (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ (some (i, n))) (hh : Γ.hist i n = some h)
    (hB : m.2.1.F.records h.rid = some B) (hT : m.1.tracks h.rid = some T) {u : G.Table} (hu : Matches X m Γ u) (e : G.Entry)
    {y : G.Spot} (hy : Ends m i h y) : h.L.padded (tbl m u h.P) i e y = closing m i h B T e y := by
  by_cases nb : y.IsBundle
  · obtain ⟨b, rfl⟩ := nb
    exact fixed_bundle ok hX hs hh hB hT hu e hy
  · exact fixed_plain ok hX hs hh hB hT hu e hy nb

/-- The padded terms for uniform values `w`. -/
def spreadOut (m : Mid G) (i : G.H) (h : Past G) (c w : G.Msg) : G.Msg := fun y =>
  if Served i h y then (if Ends m i h y then c y else w y) else 0

/-- The distribution of the padded terms. -/
theorem law (ok : G.Ok) (hX : X.Ok M) (hs : Backed X M m Γ (some (i, n))) (hh : Γ.hist i n = some h) (hp : i ∈ h.P.preparers)
    (lt : h.v.len < h.P.last) (hB : m.2.1.F.records h.rid = some B) (hT : m.1.tracks h.rid = some T) (e : G.Entry)
    (g : G.Msg → ℝ≥0∞) : mean (post X m Γ) (fun u => g (h.L.padded (tbl m u h.P) i e)) =
      mean (unif G.Msg) fun w => g (spreadOut m i h (closing m i h B T e) w) := by
  have one : ∀ δ, mean (post X m Γ) (fun u => g (h.L.padded (tbl m (shift m i h δ u) h.P) i e)) =
      mean (post X m Γ) fun u => g (h.L.padded (tbl m u h.P) i e) := fun δ =>
    Pingo.Engine.Proof.mean_on_equiv (shift m i h δ) (keeps hX hs.1 hh hp lt δ) fun u => g (h.L.padded (tbl m u h.P) i e)
  rw [← mean_const (unif G.Msg) (mean (post X m Γ) _), mean_congr (unif G.Msg) fun δ _ => (one δ).symm, mean_comm,
    ← mean_const (post X m Γ) (mean (unif G.Msg) _)]
  refine mean_congr _ fun u hu => ?_
  have hu := Pingo.Engine.Proof.on_passes hs.2 hu
  rw [← mean_unif_equiv (Equiv.addLeft (h.L.padded (tbl m u h.P) i e)) fun w => g (spreadOut m i h (closing m i h B T e) w)]
  refine mean_congr _ fun δ _ => congrArg g (funext fun y => ?_)
  rw [moves ok hX hs.1 hh, spreadOut]
  by_cases a : Served i h y
  · by_cases b : Ends m i h y
    · simp only [a, b, not_true, and_false, if_false, if_true, add_zero]
      exact fixed ok hX hs.1 hh hB hT hu e b
    · simp [a, b]
  · have a' : ¬ (h.L.req.prog.when y = h.L.view.len + 1 ∧ i ∈ h.L.req.prog.senders y) := a
    simp only [a, false_and, if_false, add_zero, Live.padded, if_neg a']

end Pads

end SeedEngine.Proof.Game
