import Rime.Mldsa87.Witness.CombineStatement
import Rime.Mldsa87.Witness.Honest.Sess
/-! # The values of an honest session on a table, and the claim Signs -/
open Rime.Mldsa87.MaskedForm.Model Rime.Mldsa87.MaskedForm.Witness.Honest Rime.Mldsa87.MaskedForm.Witness.Honest.Meet Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Combine
open Classical Finset Function Common Rime.Mldsa87.MaskedForm.Masked Rime.Mldsa87.MaskedForm.Witness.Honest Rime.Mldsa87.MaskedForm.Witness.Honest.Meet
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted.OneH.Live (Path path_bind)
open Shared.Games.Roster.Core.Wit (path_iff path_bind_iff path_map_iff)
open Rime.Live.Sign (ev ev_bind ev_call ev_each ev_ite ev_map ev_mem ev_pure ev_sample fixed_noDraw fixed_via mem_bind mem_each mem_ev mem_unif nd_bind nd_call nd_each nd_ite nd_map nd_pure all_bind all_pure byte msgOf)
open Rime.Mldsa87.Live.Sign (Handler)
open Rime.Mldsa87.MaskedForm.Live.Sign (nd_digest)
open Rime.Lemmas.OneRound.Lat (app_scale)
attribute [local irreducible] keyCheck gaussianSample cells choose admissible accept maskOf
variable {ρ : Row} {W : World ρ.n} {α β : Type} {τ : (z : Ora (Model.signer ρ W)) → z.Ans} {B : Prop}
def Upto (τ : (z : Ora (Model.signer ρ W)) → z.Ans) (B : Prop) (p : Honest.Run ρ W α) (Q : α → Prop) : Prop :=
  ∀ o, Lifted.OneH.Live.Path τ p.run o → (o = .error true ∧ B) ∨ ∃ a, o = .ok a ∧ Q a
theorem upto_bind {p : Honest.Run ρ W α} {f : α → Honest.Run ρ W β} {P Q} (h : Upto τ B p P) (h' : ∀ a, P a → Upto τ B (f a) Q) :
    Upto τ B (p >>= f) Q := by
  intro o e
  obtain ⟨r, a, b⟩ := path_bind_iff (p := p.run) |>.1 e
  rcases h r a with ⟨rfl, u⟩ | ⟨x, rfl, m⟩
  · exact .inl ⟨Eq.symm b, u⟩
  · exact h' x m o b
theorem upto_pure {a : α} {Q : α → Prop} (h : Q a) : Upto τ B (pure a) Q := fun _ e => .inr ⟨a, Eq.symm e, h⟩
theorem upto_each : ∀ {n : ℕ} {f : Fin n → Honest.Run ρ W α} {Q : Fin n → α → Prop}, (∀ i, Upto τ B (f i) (Q i)) →
    Upto τ B (each n f) fun v => ∀ i, Q i (v i)
  | 0, _, _, _ => upto_pure fun i => i.elim0
  | _ + 1, _, _, h => upto_bind (h 0) fun _ a => upto_bind (upto_each fun i => h i.succ) fun _ b => upto_pure (Fin.cases a b)
theorem upto_lift {q : X (Model.signer ρ W) α} {Q : α → Prop} (h : ∀ a, Lifted.OneH.Live.Path τ q a → Q a) : Upto τ B (ExceptT.lift q) Q := fun _ e =>
  let ⟨a, b, c⟩ := path_map_iff.1 e; .inr ⟨a, c.symm, h a b⟩
theorem upto_member {a i} {q : Z ρ W α} {Q : α → Prop} (h : ∀ o, Lifted.OneH.Live.Path (hand τ (a i)) q o → Q o) : Upto τ B (member a i q) Q :=
  upto_lift fun o e => h o ((path_hand ..).1 e)
theorem upto_stop (c : Prop) (b : ¬ c → B) : Upto τ B (must true (test c)) fun _ => c := by
  unfold test; split
  · next h => exact upto_pure h
  · next h => exact fun _ e => .inl ⟨Eq.symm e, b h⟩
theorem upto_test {c : Prop} (h : c) : Upto τ B (must false (test c)) fun _ => True := by
  unfold test; rw [if_pos h]; exact upto_pure trivial
theorem sign_answers {g : Group (Model.setting ρ W)} {a : Held (Model.setting ρ W)} {s : Store ρ W} {hd v c sd o} {pad : Fin ρ.n → Wraps ρ}
    {pk : Fin ρ.K → Option Pick} (e : s.revealed hd = some (v, c))
    (t : ∀ j ∈ c.S.1, τ (.s (.commit g.gid j (sd j))) = (c.commits j, pad j))
    (p : ∀ k, pickAt (fun y => τ (.f y)) g.A g.key ρ.hidden c.mu (openSum ρ.t (c.sum k - ∑ j ∈ c.S.1, pad j k)) = pk k)
    (n : ∃ k, (pk k).isSome) (h : Lifted.OneH.Live.Path (hand τ a) (session g a.toShare (.sign hd sd) s) o) :
    ∃ X, o.1 = some fun k => (pk k).elim none fun y => ev (hand τ a) (share a.toShare c.S v X k y.c) := by
  have e₁ : ev (hand τ a) (each ρ.n fun j => if j ∈ c.S.1 then Masked.H (.commit g.gid j (sd j)) else pure (c.commits j, 0)) =
      fun j => (c.commits j, if j ∈ c.S.1 then pad j else 0) := by
    rw [ev_each]; funext j; split
    · next m => exact t j m
    · rfl
  have e₂ : ev (hand τ a) (picks g fips c (∑ j, if j ∈ c.S.1 then pad j else 0)) = pk := by
    rw [sum_ite_mem, univ_inter, picks, ev_each]; funext k
    rw [ev_pick' (φ := fun y => τ (.f y)) fun _ => rfl, ← p, Finset.sum_apply]
  simp only [session, e] at h
  replace h := (sure_bind (by exact nd_each _ _ fun _ => nd_ite _ (nd_call _) trivial)).1 h
  erw [e₁] at h
  rw [if_pos (by exact fun _ => rfl)] at h
  replace h := (sure_bind (by exact nd_each _ _ fun _ => nd_steer (fun _ => nd_call _) _ _ _ _ _)).1 h
  erw [e₂] at h
  rw [if_pos n] at h
  replace h := (sure_bind (by exact nd_each _ _ fun k => by cases pk k; exacts [trivial, nd_share _ _ _ _ _])).1
    ((sure_bind (by exact nd_call _)).1 h)
  cases h
  refine ⟨ev (hand τ a) (Masked.H (.challenges c.ssid fun k => (pk k).elim (List.replicate 64 0) (·.ctilde))), congrArg some ?_⟩
  rw [ev_each]; funext k; cases pk k <;> rfl
variable (τ) (g : Group (Model.setting ρ W)) (a : Fin ρ.n → Held (Model.setting ρ W)) (S : SignerSet (Model.setting ρ W)) (ctx msg : Bytes) (salt : Fin ρ.n → Key)
def picksAt (v : Fin ρ.n → Values ρ) (k : Fin ρ.K) : Option Pick :=
  pickAt (fun y => τ (.f y)) g.A g.key ρ.hidden (muAt (fun y => τ (.f y)) g.pk (format ctx msg))
    (openSum ρ.t (∑ i ∈ S.1, (cellOf (image g.A (((v i).nonce k).getD 0))).wrap))
def Shape (m : Honest.Signed ρ W) : Prop := ∃ hd : Fin ρ.n → Dig, (m.v = fun i => vals τ g (a i) (hd i) (salt i)) ∧
  m.pick = picksAt τ g S ctx msg m.v ∧ ∀ i ∈ S.1, ∃ X, ∀ k,
    m.z i k = (m.pick k).elim none fun y => ev (hand τ (a i)) (share (a i).toShare S (m.v i) X k y.c)
def Stop : Prop := ∃ hd : Fin ρ.n → Dig, (¬ ∀ i ∈ S.1, ∀ k, ((vals τ g (a i) (hd i) (salt i)).nonce k).isSome) ∨
  ¬ ∃ k, (picksAt τ g S ctx msg (fun i => vals τ g (a i) (hd i) (salt i)) k).isSome
variable {τ g a S ctx msg salt}
theorem meeting_shape (ag : ∀ i, (a i).i = i) (len : ctx.length < 256) :
    Upto τ (Stop τ g a S ctx msg salt) (meeting g a S ctx msg salt) (Shape τ g a S ctx msg salt) := by
  refine upto_bind (upto_each fun i => upto_member fun o e => offer_path e) fun o₁ h₁ => ?_
  refine upto_bind (upto_each (Q := fun i hd => (o₁ i).2.1.offered hd) fun i => ?_) fun hd h₂ => ?_
  · obtain ⟨hd, e, u⟩ := h₁ i; rw [e]; exact upto_pure u
  refine upto_bind (upto_each (Q := fun i v => v = vals τ g (a i) (hd i) (salt i)) fun i => upto_member fun o e =>
    (sure (Live.Sign.M.nd_values g _ _ _)).1 e) fun v h₃ => ?_
  obtain rfl : v = fun i => vals τ g (a i) (hd i) (salt i) := funext h₃
  refine upto_bind (upto_stop _ fun u => ⟨hd, .inl u⟩) fun _ n => ?_
  refine upto_bind (upto_each fun i => upto_member (Q := fun o => i ∈ S.1 → _) fun o e m => commit_path (h₂ i) (n i m) e) fun o₂ h₄ => ?_
  refine upto_bind (upto_test fun i m => by obtain ⟨⟨_, e⟩, -⟩ := h₄ i m; rw [e]; rfl) fun _ _ => ?_
  have cm (i) (m : i ∈ S.1) : ((o₂ i).1.getD 0).1 = (vals τ g (a i) (hd i) (salt i)).commit := by obtain ⟨⟨_, e⟩, -⟩ := h₄ i m; rw [e]; rfl
  refine upto_bind (upto_each fun i => upto_member (Q := fun o => i ∈ S.1 → _) fun o e m =>
    reveal_path (h₄ i m).2 ((ag i).symm ▸ m) len ((ag i).symm ▸ cm i m) e) fun o₃ h₅ => ?_
  refine upto_bind (upto_test fun i m => by rw [(h₅ i m).1]; rfl) fun _ _ => ?_
  refine upto_bind (upto_lift fun mu e => ((sure (nd_digest _ (fun _ => nd_call _) _ _)).1 e).trans
    (ev_mu' (φ := fun y => τ (.f y)) (fun _ => rfl) _ _)) fun mu h₆ => ?_
  subst h₆
  refine upto_bind (upto_lift (Q := (· = picksAt τ g S ctx msg fun i => vals τ g (a i) (hd i) (salt i))) fun pk e =>
    ((sure (nd_each _ _ fun _ => nd_steer (fun _ => nd_call _) _ _ _ _ _)).1 e).trans ?_) fun pk h₇ => ?_
  · rw [ev_each]; funext k; exact ev_pick' (φ := fun y => τ (.f y)) (fun _ => rfl) ..
  subst h₇
  refine upto_bind (upto_stop _ fun u => ⟨hd, .inr u⟩) fun _ some => ?_
  refine upto_bind (upto_each fun i => upto_member (Q := fun o => i ∈ S.1 → _) fun o e m => sign_answers
    (pad := fun j => (vals τ g (a j) (hd j) (salt j)).pad) (h₅ i m).2.1 (fun j q => ?_) (fun k => ?_) some e) fun o₄ h₈ => ?_
  · have := vals_cm τ g (a j) (hd j) (salt j)
    rw [ag j] at this
    show τ (.s (.commit g.gid j ((o₃ j).1.getD 0))) = (((o₂ j).1.getD 0).1, _)
    rw [(h₅ j q).1, cm j q]; exact this
  · refine congrArg (fun w => pickAt _ _ _ _ _ (openSum ρ.t w)) ?_
    show (∑ j ∈ S.1, ((o₂ j).1.getD 0).2.1) k - ∑ j ∈ S.1, _ = _
    rw [Finset.sum_apply, ← sum_sub_distrib]
    exact sum_congr rfl fun j q => by obtain ⟨⟨_, e⟩, -⟩ := h₄ j q; rw [e]; exact add_sub_cancel_right ..
  refine upto_bind (upto_test fun i m => by obtain ⟨_, e⟩ := h₈ i m; rw [e]; rfl) fun _ _ => upto_pure ⟨hd, rfl, rfl, fun i m => ?_⟩
  obtain ⟨X, e⟩ := h₈ i m
  exact ⟨X, fun k => by show ((o₄ i).1.getD _) k = _; rw [e]; rfl⟩

attribute [local irreducible] sampleInBall w1Encode take in
theorem pick_shape {φ A t n mu w y} (h : pickAt φ A t n mu w = some y) : ∃ j, y.point = mu ++ w1Encode ((cells A n w).w1 j) ∧
    y.ctilde = take 64 (φ y.point) ∧ y.c = sampleInBall (φ y.ctilde) := by
  simp only [pickAt, steer, ev_bind, ev_each, ev_map, ev_pure, ev_call] at h
  obtain ⟨j, -, e⟩ := Option.map_eq_some_iff.1 h
  subst e
  exact ⟨j, rfl, rfl, rfl⟩
theorem combine_some {A t w1 ct c z σ} (h : combine A t w1 ct c z = some σ) : ∃ η, σ = ⟨ct, z, η⟩ ∧
    size (centred z) < 524288 - 120 ∧ ∀ p, useHint (η p) ((A.app z - scale c fun i => ((high t i).val * 2 ^ 13 : Fq)) p) = w1 p := by
  have e (r : Vec 8 Fq) (p : Fin (8 * 256)) : (Vector.ofFn r)[p] = r p := by
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
  simp only [combine, e] at h
  obtain ⟨u, h⟩ := Option.ite_none_right_eq_some.1 h
  exact ⟨_, (Option.some.inj h).symm, u.1, u.2.1⟩
theorem combine_verifies {rho A t w1 z σ m} {φ : Bytes → Out} (hφ : ∀ y, τ (.f y) = φ y) {y : Pick}
    (e₁ : y.point = muAt φ ⟨rho, A, high t⟩ m ++ w1Encode w1) (e₂ : y.ctilde = take 64 (φ y.point)) (e₃ : y.c = sampleInBall (φ y.ctilde))
    (h : combine A t w1 y.ctilde y.c z = some σ) : let f (y : Bytes) : X (Model.signer ρ W) Out := call (Ora.f y)
    fixed τ (verify f ⟨rho, A, high t⟩ m σ) = .pure True ∧
      ∀ b, Strong.sigDecode b = some σ → fixed τ (pointOf f ⟨rho, A, high t⟩ m b) = .pure (some y.point) := by
  intro f
  obtain ⟨η, rfl, c₁, c₂⟩ := combine_some h
  have nr (s : Sig) : NoDraw (recompute f ⟨rho, A, high t⟩ m s) :=
    nd_bind (nd_digest _ (fun _ => nd_call _) _ _) fun _ => nd_bind (nd_call _) fun _ => trivial
  have nv (s : Sig) : NoDraw (verify f ⟨rho, A, high t⟩ m s) := nd_bind (nr s) fun _ => nd_bind (nd_call _) fun _ => trivial
  have hf (x) : ev τ (f x) = φ x := hφ x
  have r (η) (u : ∀ p, useHint (η p) ((A.app z - scale y.c fun i => ((high t i).val * 2 ^ 13 : Fq)) p) = w1 p) :
      ev τ (recompute f ⟨rho, A, high t⟩ m ⟨y.ctilde, z, η⟩) = (muAt φ ⟨rho, A, high t⟩ m, w1, y.c) := by
    simp only [recompute, ev_bind, ev_pure, ev_mu' hf, hf, ← e₃]
    exact congrArg (fun w => (_, w, _)) (funext u)
  have q (η) (u : ∀ p, useHint (η p) ((A.app z - scale y.c fun i => ((high t i).val * 2 ^ 13 : Fq)) p) = w1 p) :
      ev τ (verify f ⟨rho, A, high t⟩ m ⟨y.ctilde, z, η⟩) = True := by
    simp only [verify, ev_bind, r η u, ev_pure, hf, ← e₁, ← e₂]
    exact eq_true ⟨c₁, trivial⟩
  refine ⟨by rw [fixed_noDraw τ (nv _), q _ c₂], fun b d => ?_⟩
  rw [pointOf, d, Option.elim_some, fixed_noDraw τ (by exact nd_bind (nv _) fun _ => nd_bind (nr _) fun _ => trivial)]
  simp only [ev_bind, q _ c₂, r _ c₂, ev_pure, if_true, e₁]
theorem app_add (A : Mat) (u w : Vec 7 Fq) : A.app (u + w) = A.app u + A.app w := by
  funext c; simp [Mat.app, ringMul, mul_add, sum_add_distrib]
theorem app_sum {ι : Type} (A : Mat) (s : Finset ι) (f : ι → Vec 7 Fq) : A.app (∑ i ∈ s, f i) = ∑ i ∈ s, A.app (f i) := by
  induction s using Finset.induction_on with
  | empty => funext c; simp [Mat.app, ringMul]
  | insert a s h ih => rw [sum_insert h, sum_insert h, app_add, ih]
theorem images {ι : Type} (A : Mat) (s : Finset ι) (f : ι → Pair) :
    ∑ i ∈ s, image A (f i) = A.app (modq (∑ i ∈ s, (f i).1)) + modq (∑ i ∈ s, (f i).2) := by
  rw [Meet.modq_sum, Meet.modq_sum, app_sum, ← sum_add_distrib]; rfl
theorem scale_add' {n : ℕ} (c : Challenge) (u w : Vec n Fq) : scale c (u + w) = scale c u + scale c w := by
  funext i; simp only [scale, ringMul, Pi.add_apply, mul_add, sum_add_distrib]
theorem signs : Signs := by
  intro ρ hρ W τ g E a S ctx msg salt m ag len run k fl f
  obtain ⟨hd, -, pk, -⟩ : Shape τ g a S ctx msg salt m := by
    rcases meeting_shape (fun i => (ag.2 i).1) len _ (path_iff.2 run) with ⟨e, -⟩ | ⟨_, e, s⟩ <;> cases e
    exact s
  rcases meeting_holds ρ hρ W τ g E a S ctx msg salt ag len _ run with e | ⟨_, e, s⟩ <;> cases e
  obtain ⟨y, hy, rel, sum⟩ := s k fl
  obtain ⟨j, e₁, e₂, e₃⟩ := pick_shape ((congrFun pk k).symm.trans hy)
  refine ⟨y, hy, j, ?_, rel, ?_, fun σ c => combine_verifies (fun _ => rfl) e₁ e₂ e₃ c⟩
  · rw [e₁]; exact List.drop_left' (by rw [muAt, take, List.length_take, List.length_ofFn]; rfl)
  · have key : g.key = g.A.app (modq (∑ C, (E C).1)) + modq (∑ C, (E C).2) := by
      rw [Group.key, sum_congr rfl fun C _ => ag.1 C, images]
    rw [total, sum, app_add, app_add, Lemmas.OneRound.Lat.app_scale, key, scale_add', images]
    simp only [nonce]
    abel
end Rime.Mldsa87.MaskedForm.Witness.Combine
