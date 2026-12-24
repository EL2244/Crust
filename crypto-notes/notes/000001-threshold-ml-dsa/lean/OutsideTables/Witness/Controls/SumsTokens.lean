import OutsideTables.Witness.Controls.SumsLocks

/-! # Controls: wraps, tokens and responses

Each claim is on the sums that a coordinator reads under fixed oracles, beside the messages of the hand-off. None is played in a whole game. -/
noncomputable section
namespace OutsideTables.Wire.Controls.Sums
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name Item Position Fp)
variable {p : Profile} {R : Rings p} (s : Scene R) (g : Tables R)

namespace Scene
/-- The sums `a` in `K` with the wraps taken off, where `G` is read at the sums modulo `P` plus the named parts. -/
def peeled (S : Finset p.Holder) (n : Name) (a : p.Place → R.Tok × (Bool → R.K)) : Wrap R := (fun t => (a t).2) - ∑ t,
  let k := p.keeper (.attempt n) t
  if k ∈ s.C then 0 else (g (.oracle (.wrap n k ((a t).1 + ((s.ν n.unpair.1).token n k).1))) : Wrap R) - s.wrapped g S n k
/-- The sum under Respond, the messages for `y` and the values of `G(V, ·)` at the values `x` plus the named parts add up to `∑ y_a + c s₁`, for all noises. -/
def Opens (l : Listing p) (i : ℕ) (π : Pick) (v : Fp) (x : p.Place → R.Tok × R.K) : Prop := let n := (l.at i).attempt; ∀ y : p.Helper → Pair,
  s.read g (.respond l i π v) + ∑ a ∈ p.wide n \ s.C, s.covered g l.signers n (y a) a + ∑ t, (let k := p.keeper (.attempt n) t
    if k ∈ s.C then 0 else cover g n k (((x t).1, fun _ => (x t).2) + (s.ν n.unpair.1).token n k)) =
  ∑ a ∈ p.wide n \ s.C, modq (y a).1 + scale π.chal (modq s.key.2.1)
end Scene
set_option synthInstance.maxSize 1024 in
instance : AddCommGroup (p.Helper → p.Holder → Parts R) := inferInstance
/-- The oracles with the stream of `a` and `j` for the wraps moved by `w`, or with other streams for the attempt `n`. -/
def bumped (n : Name) (a : p.Helper) (j : p.Holder) (w : Wrap R) : Tables R :=
  update g (.parts n) fun a' j' => g (.parts n) a' j' + if a' = a ∧ j' = j then (0, w, 0) else 0
def parted (n : Name) (r : p.Helper → p.Holder → Parts R) : Tables R := update g (.parts n) r

variable {s g} {ε ε' : ℝ} {l l' : Listing p} {i i' : ℕ} {π π' : Pick} {v v' : Fp}
variable (h : Fine s.C s.C' s.Cs R ε ε')
include h
theorem peeled_eq {S n} {a : p.Place → R.Tok × (Bool → R.K)} (e : ∀ t, (a t).1 = (s.hidden g S n t).1) : s.peeled g S n a = (fun t => (a t).2) - s.wraps g S n := by
  rw [Scene.peeled, wraps_eq h]
  refine congrArg _ (sum_congr rfl fun t _ => ?_)
  simp only [Scene.honest]
  split_ifs with c
  · rfl
  · rw [e, Scene.hidden, Scene.honest, if_neg c]; rfl
theorem opens_of {x : p.Place → R.Tok × R.K} (e : ∀ t, let n := (l.at i).attempt; let k := p.keeper (.attempt n) t
    k ∉ s.C → Scene.cover g n k (((x t).1, fun _ => (x t).2) + (s.ν n.unpair.1).token n k) = Scene.cover g n k (s.token g l.signers n k)) :
    s.Opens g l i π v x := fun y => by
  rw [← response_opens h y]
  refine congrArg _ (sum_congr rfl fun t _ => ?_)
  simp only [Scene.honest]
  split_ifs with c
  exacts [rfl, e t c]
theorem opens_hidden {x : p.Place → R.Tok × R.K} (e : ∀ t, x t = ((s.hidden g l.signers (l.at i).attempt t).1, (s.hidden g l.signers (l.at i).attempt t).2 true)) :
    s.Opens g l i π v x := opens_of h fun t c => by simp only [e, Scene.hidden, Scene.honest, if_neg c]; rfl

/-- Control, on two sums under Respond. If the honest signers respond on one attempt under the challenges `c` and `c'`, the two sums differ by `c s₁ - c' s₁`. No pad, token or
wrap stands in the way, so all rests on the marks. -/
theorem two_responds (S : l'.signers = l.signers) (a : (l'.at i').attempt = (l.at i).attempt) :
    s.read g (.respond l i π v) - s.read g (.respond l' i' π' v') = scale π.chal (modq s.key.2.1) - scale π'.chal (modq s.key.2.1) := by
  rw [read_respond h, read_respond h, S, a, add_sub_add_right_eq_sub]

variable (k : s.Has (l.at i).kit)
include k
/-- On true values the tokens `κ^P` and `κ^b` show, for the verdict `b`. -/
theorem true_values : let n := (l.at i).attempt; let v := s.number (l.at i) π.chal; let a := s.answered g l i π v 0; let b := s.verdict (l.at i).kit v
    ∀ t, (a t).1 = (s.hidden g l.signers n t).1 ∧ s.peeled g l.signers n a t b = (s.hidden g l.signers n t).2 b := by
  intro n v a b t
  have e (t) : (a t).1 = (s.hidden g l.signers n t).1 := by simp [a, v, n, answered_eq h k]
  exact ⟨e t, by rw [peeled_eq h e]; simp [a, b, v, n, answered_eq h k]⟩
/-- **At a pass on true values the response opens. At a refusal the sums for the accept token are uniform,** for `λ' ≠ 0`. This alone does not keep the token shut: it also holds
if both tokens read one stream, where the reject token gives it (`marks_needed`). -/
theorem opens_at_pass : let n := (l.at i).attempt; let v := s.number (l.at i) π.chal; let a := s.answered g l i π v 0
    (s.verdict (l.at i).kit v = true → s.Opens g l i π v fun t => ((a t).1, s.peeled g l.signers n a t true)) ∧
    (s.verdict (l.at i).kit v = false → (g .locks).2 ≠ 0 →
      (unif (GuardP R × Guard2 R)).map (fun y t => (s.answered (guarded g (l.at i).kit y) l i π v 0 t).2 true) = unif (p.Place → R.K)) :=
  ⟨fun b => opens_hidden h fun t => Prod.ext (true_values h k t).1 (b ▸ (true_values h k t).2),
    fun b ne => (answer_uniform h k 0).2.1 true (by simpa [lack2, b] using ne)⟩

/-- Control, on the sums under Answer. Let the keeper at the place `t` be corrupt, and let `λ'` and its factor `f¹` be nonzero. With no wraps, the sum for the accept token at `t` is
zero exactly if the kit passes at the told number, also at a false one. With the wraps, move the stream of one honest keeper and signer and the value of `G` at
this keeper's token `κ^P` by uniform values. Then all sums in `K` and this keeper's message for the wraps are uniform together. This token is shut at a false number
(`guess_lock`). -/
theorem wraps_needed {t : p.Place} (ht : p.keeper (.attempt (l.at i).attempt) t ∈ s.C) (ne : (g .locks).2 ≠ 0) (hf : (g (.guards (l.at i).kit)).2.2 t true ≠ 0)
    (σ : R.L) : let n := (l.at i).attempt
    ((s.answered (bent (some .wraps) g) l i π v (σ, 0) t).2 true = 0 ↔ s.verdict (l.at i).kit v) ∧
    ∀ t₀ j, let a := p.keeper (.attempt n) t₀; a ∉ s.C → j ∈ l.signers \ s.Cs → (unif (Wrap R × Wrap R)).map (fun w =>
      let g' := update (bumped g n a j w.1) (.oracle (.wrap n a (s.token g l.signers n a).1)) w.2
      ((fun t => (s.answered g' l i π v (σ, 0) t).2, s.wrapped g' l.signers n a) : Wrap R × Wrap R)) = unif _ := by
  refine ⟨?_, fun t₀ j ha hj => ?_⟩
  · have w : s.wraps (bent (some .wraps) g) l.signers (l.at i).attempt = 0 := by simp [Scene.wraps, Scene.honest, Scene.parts, bent, Prod.snd_sum, Prod.fst_sum]
    rw [answered_eq h k, w, corrupt_hidden ht]
    cases s.verdict (l.at i).kit v <;> simp [bent, ne, hf]
  · set n := (l.at i).attempt
    set a := p.keeper (.attempt n) t₀
    refine unif_affine (AddMonoidHom.mk' (fun w : Wrap R × Wrap R => (w.1, w.2 - w.1)) fun x y => by ext <;> simp; abel) (fun x => ⟨(x.1, x.2 + x.1), by simp⟩)
      (fun t => (s.answered g l i π v (σ, 0) t).2, -(s.parts g l.signers n a).2.1) fun w => ?_
    set g' := update (bumped g n a j w.1) (.oracle (.wrap n a (s.token g l.signers n a).1)) w.2
    change ((fun t => (s.answered g' l i π v (σ, 0) t).2, s.wrapped g' l.signers n a) : Wrap R × Wrap R) = _
    have o (z) (hz : ∀ y, z ≠ .oracle y) : g' z = bumped g n a j w.1 z := update_of_ne (hz _) ..
    have q (a') : s.parts g' l.signers n a' = s.parts g l.signers n a' + if a' = a then (0, w.1, 0) else 0 := by
      simp only [Scene.parts, o (.parts n) (by simp), bumped, update_self, sum_add_distrib]
      by_cases e : a' = a <;> simp [e, hj]
    have tok (a') : (s.parts g' l.signers n a').2.2 = (s.parts g l.signers n a').2.2 := by rw [q]; split_ifs <;> simp
    have hid : s.hidden g' l.signers n = s.hidden g l.signers n := by simp only [Scene.hidden, tok]
    have wr : s.wraps g' l.signers n = s.wraps g l.signers n + w.1 := by
      have one (t') : s.honest (.attempt n) (fun a => (s.parts g' l.signers n a).2.1) t' =
          s.honest (.attempt n) (fun a => (s.parts g l.signers n a).2.1) t' + if t' = t₀ then w.1 else 0 := by
        simp only [Scene.honest, q]
        by_cases e : t' = t₀
        · simp [e, a, show p.keeper (.attempt n) t₀ ∉ s.C from ha]
        · simp [e, show p.keeper (.attempt n) t' ≠ a from (h.ok.keepers.1 _).ne e]
      simp [Scene.wraps, one, sum_add_distrib]
    have lk : g' .locks = g .locks := (o _ (by simp)).trans (update_of_ne (by simp) ..)
    have gd : g' (.guards (l.at i).kit) = g (.guards (l.at i).kit) := (o _ (by simp)).trans (update_of_ne (by simp) ..)
    refine Prod.ext (funext fun t => funext fun b => ?_) ?_
    · simp only [n] at hid wr
      simp only [answered_eq h k, hid, wr, lk, gd, Prod.fst_add, Pi.add_apply, AddMonoidHom.mk'_apply, add_assoc]
    · have : s.token g' l.signers n a = s.token g l.signers n a := by rw [Scene.token, tok]; rfl
      have val : (g' (.oracle (.wrap n a (s.token g l.signers n a).1)) : Wrap R) = w.2 := update_self ..
      rw [Scene.wrapped, this, val, q, if_pos rfl]
      simp only [Prod.snd_add, Prod.fst_add, AddMonoidHom.mk'_apply]; abel

/-- Control, on the sums under Answer and Respond. If both tokens in `K` read one stream, the reject token gives the accept token, and the response opens at a refusal on
true values. No claim here shows the side with a mark for each token. -/
theorem marks_needed : let n := (l.at i).attempt; let v := s.number (l.at i) π.chal; let g' := bent (some .marks) g; let a := s.answered g' l i π v 0
    s.verdict (l.at i).kit v = false → s.Opens g' l i π v fun t => ((a t).1, s.peeled g' l.signers n a t false) := fun b =>
  opens_hidden h fun t => Prod.ext (true_values h k t).1 ((b ▸ (true_values h k t).2).trans (by
    simp only [Scene.hidden, Scene.honest]; split_ifs
    · rfl
    · simp [Scene.parts, bent, Prod.snd_sum]))
/-- Control, on the sums under Answer and Respond. If the stream for `y` reads `κ^P` alone, the response opens on a true number and a true `e^P`, whatever the verdict and `e²` are.
With both tokens it is read at the accept token, whose sums are uniform at a refusal (`opens_at_pass`). -/
theorem cover_needed (x : R.K) : let v := s.number (l.at i) π.chal; let g' := bent (some .cover) g
    s.Opens g' l i π v fun t => ((s.answered g' l i π v (0, x) t).1, 0) := opens_of h fun t c => by
  have e : (s.answered (bent (some .cover) g) l i π (s.number (l.at i) π.chal) (0, x) t).1 =
      (s.parts (bent (some .cover) g) l.signers (l.at i).attempt (p.keeper (.attempt (l.at i).attempt) t)).2.2.1 := by
    simp [answered_eq h k, Scene.hidden, Scene.honest, c]
  have b (n a x x') : (bent (some .cover) g (.oracle (.cover n a x x')) : Vec 5 Fq) = g (.oracle (.cover n a x 0)) := by rw [bent, if_pos rfl]
  rw [Scene.cover, Scene.cover, b, b, Prod.fst_add, e]; rfl
/-- Control, on two attempts of one set `S` with the same keepers. If the labels of tokens do not name the attempt, the tokens that show at a pass on the first one open the
response of the second one, at each told number. With the attempt in the label, the streams of the second attempt leave the sums on the first one as they
are, and make its tokens uniform at each honest place. -/
theorem attempts_needed (S : l'.signers = l.signers) (a : p.keeper (.attempt (l'.at i').attempt) = p.keeper (.attempt (l.at i).attempt)) :
    let n := (l.at i).attempt; let n' := (l'.at i').attempt; let v := s.number (l.at i) π.chal; let g' := bent (some .attempts) g; let u := s.answered g' l i π v 0
    (s.verdict (l.at i).kit v = true → s.Opens g' l' i' π' v' fun t => ((u t).1, s.peeled g' l.signers n u t true)) ∧
    (n' ≠ n → (∀ r, s.answered (parted g n' r) l i π v 0 = s.answered g l i π v 0) ∧ ∀ t, p.keeper (.attempt n') t ∉ s.C → (l.signers \ s.Cs).Nonempty →
      (unif (p.Helper → p.Holder → Parts R)).map (fun r => s.hidden (parted g n' r) l.signers n' t) = unif _) := by
  refine ⟨fun b => opens_hidden h fun t => ?_, fun ne => ⟨fun r => funext fun t => ?_, fun t ht ⟨j, hj⟩ => ?_⟩⟩
  · have e : s.hidden (bent (some .attempts) g) l'.signers (l'.at i').attempt t = s.hidden (bent (some .attempts) g) l.signers (l.at i).attempt t := by
      simp [Scene.hidden, Scene.honest, a, S, Scene.parts, bent, Prod.snd_sum]
    rw [e]; exact Prod.ext (true_values h k t).1 (b ▸ (true_values h k t).2)
  · have e := same_parts (s := s) (g := g) (g' := parted g (l'.at i').attempt r) (n := (l.at i).attempt) (update_of_ne (by simpa using ne.symm) ..) l.signers
    have lk : parted g (l'.at i').attempt r .locks = g .locks := update_of_ne (by simp) ..
    have gd : parted g (l'.at i').attempt r (.guards (l.at i).kit) = g (.guards (l.at i).kit) := update_of_ne (by simp) ..
    simp only [answered_eq h k, e, lk, gd]
  · refine unif_affine (AddMonoidHom.mk' (fun r : p.Helper → p.Holder → Parts R => (∑ j ∈ l.signers \ s.Cs, r (p.keeper (.attempt (l'.at i').attempt) t) j).2.2)
      fun x y => by simp [sum_add_distrib]) (fun x => ⟨fun _ j' => if j' = j then (0, 0, x) else 0, by simp [hj]⟩) 0 fun r => ?_
    simp [Scene.hidden, Scene.honest, ht, Scene.parts, parted]

end OutsideTables.Wire.Controls.Sums
