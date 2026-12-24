import LowerBounds.Aggregate.History.Statement
import LowerBounds.Aggregate.Proof.World
/-! # The history moves into the world

Give set-up a table of its own, drawn with the world, and let aggregator and verifier read that table at the points that
set-up called. The mix of the two tables is uniform, and the list now depends on the world alone. The signers see no
change unless set-up called a value that they draw. -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset LowerBounds.Oracle

section Trees
variable {X Y O : Type}
/-- The table that is `H₀` on the listed points and `H` elsewhere. -/
def mix (l : List X) (H₀ H : X → Y) : X → Y := fun x => if x ∈ l then H₀ x else H x
/-- The program that answers the listed points from `H₀` with no call. -/
def known (l : List X) (H₀ : X → Y) : Alg X Y O → Alg X Y O
  | .ret o => .ret o
  | .ask _ x k => if x ∈ l then known l H₀ (k (H₀ x)) else .ask () x fun y => known l H₀ (k y)

theorem known_spec (l : List X) (H₀ H : X → Y) (p : Alg X Y O) :
    (known l H₀ p).run H = p.run (mix l H₀ H) ∧ (asked H (known l H₀ p)).length ≤ (asked (mix l H₀ H) p).length := by
  induction p with
  | ret o => exact ⟨rfl, le_rfl⟩
  | ask u x k ih =>
    by_cases h : x ∈ l
    · have e : mix l H₀ H x = H₀ x := if_pos h
      simp only [known, if_pos h, Tree.run, asked, Tree.tr, e, List.length_map, List.length_cons]
      exact ⟨(ih _).1, by have := (ih (H₀ x)).2; simp only [asked, List.length_map] at this; omega⟩
    · have e : mix l H₀ H x = H x := if_neg h
      simp only [known, if_neg h, Tree.run, asked, Tree.tr, e, List.length_map, List.length_cons]
      exact ⟨(ih _).1, by have := (ih (H x)).2; simp only [asked, List.length_map] at this; omega⟩

theorem mix_own (H₀ H : X → Y) (p : Alg X Y O) :
    p.run (mix (asked H₀ p) H₀ H) = p.run H₀ ∧ asked (mix (asked H₀ p) H₀ H) p = asked H₀ p := by
  have := Tree.run_congr H₀ (mix (asked H₀ p) H₀ H) p fun q hq => (if_pos (List.mem_map_of_mem hq)).symm
  exact ⟨this.1.symm, congrArg (List.map Prod.fst) this.2.symm⟩

theorem mix_update [DecidableEq X] {l : List X} {x : X} (hx : x ∉ l) (H₀ H : X → Y) (y : Y) :
    mix l H₀ (update H x y) = update (mix l H₀ H) x y := by
  funext u
  by_cases e : u = x
  · subst e; simp [mix, hx]
  · simp [mix, update_of_ne e]
end Trees

namespace Scheme
variable {K P Y W C S M D F : Type} {N L : ℕ} (G : Signer K P Y W C S) (A : Scheme K W C S M D N) (pick : F → M)
  (list : A.St → Fin N → M) [Fintype W] [Fintype C] [Fintype D] [Nonempty C] (Q : ℕ)

/-- The scheme whose world holds the table that set-up reads. Its verifier refuses if set-up made over `Q` calls. -/
def folded : Scheme K W C S M D N where
  Ω := A.Ω × (D × W → C)
  St := A.St × List (D × W) × (D × W → C)
  Pub := A.Pub × List (D × W) × (D × W → C)
  R := A.R
  key ω := A.key ω.1
  digest ω := A.digest ω.1
  msg ω := list ((A.setup ω.1).run ω.2)
  setup ω := .ret ((A.setup ω.1).run ω.2, asked ω.2 (A.setup ω.1), ω.2)
  shown st := (A.shown st.1, st.2)
  agg p r σ := known p.2.1 p.2.2 (A.agg p.1 r σ)
  ver st a := if st.2.1.length ≤ Q then known st.2.1 st.2.2 (A.ver st.1 a) else .ret false
  named st a := A.named st.1 a

variable (z : Coins (A.Ω × (D × W → C)) (D × W) C A.R Y F N L)
/-- The points that set-up calls. -/
def early : List (D × W) := asked z.ω.2 (A.setup z.ω.1)
/-- The coins of the first scheme: the mixed table. -/
def down : Coins A.Ω (D × W) C A.R Y F N L := ⟨z.ω.1, mix (A.early z) z.ω.2 z.H, z.r, z.ys, z.f⟩
/-- Set-up keeps its limit and calls a value that a signer draws. -/
def Ahead : Prop := (A.early z).length ≤ Q ∧ ∃ j i, G.commit (A.key z.ω.1 j) (z.ys j i) ∈ (A.early z).map Prod.snd

omit [Fintype W] [Fintype C] [Fintype D] [Nonempty C] in
theorem st_down : A.st (A.down z) = (A.setup z.ω.1).run z.ω.2 := (mix_own ..).1

omit [Fintype W] [Fintype C] [Fintype D] [Nonempty C] in
theorem sign_down (h : ∀ j i, G.commit (A.key z.ω.1 j) (z.ys j i) ∉ (A.early z).map Prod.snd) (j : Fin N) (d : D) :
    G.sign (A.key z.ω.1 j) (fun w => z.H (d, w)) (z.ys j) =
      G.sign (A.key z.ω.1 j) (fun w => mix (A.early z) z.ω.2 z.H (d, w)) (z.ys j) :=
  G.sign_congr _ _ fun i => (if_neg fun hm => h j i (List.mem_map_of_mem (f := Prod.snd) hm)).symm

theorem succeeds_folded {T QV len : ℕ} (h : (A.listed (list (A.st (A.down z)))).Succeeds G T Q QV len (A.down z))
    (hA : ¬ A.Ahead G Q z) : (A.folded list Q).Succeeds G T Q QV len z := by
  rw [st_down] at h
  obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ := h
  have hs : (A.listed (list ((A.setup z.ω.1).run z.ω.2))).st (A.down z) = (A.setup z.ω.1).run z.ω.2 := A.st_down z
  have ha : asked (A.down z).H (A.setup (A.down z).ω) = A.early z := (mix_own ..).2
  have hQ : (A.early z).length ≤ Q := by
    simp only [trace, List.length_append, ha] at h3; omega
  have hn : ∀ j i, G.commit (A.key z.ω.1 j) (z.ys j i) ∉ (A.early z).map Prod.snd := fun j i m => hA ⟨hQ, j, i, m⟩
  have e : (A.folded list Q).sigs G z = (A.listed (list ((A.setup z.ω.1).run z.ω.2))).sigs G (A.down z) :=
    funext fun j => A.sign_down G z hn j _
  unfold Succeeds Accepts
  rw [e]
  generalize (A.listed (list ((A.setup z.ω.1).run z.ω.2))).sigs G (A.down z) = σ at *
  have eo : (A.folded list Q).out z σ = (A.listed (list ((A.setup z.ω.1).run z.ω.2))).out (A.down z) σ := by
    unfold out; rw [hs]; exact (known_spec ..).1
  have ev : ∀ a, (A.folded list Q).ver ((A.folded list Q).st z) a =
      known (A.early z) z.ω.2 (A.ver ((A.setup z.ω.1).run z.ω.2) a) := fun a => if_pos hQ
  have v : ((A.folded list Q).vq z σ).length ≤ ((A.listed (list ((A.setup z.ω.1).run z.ω.2))).vq (A.down z) σ).length := by
    unfold vq; rw [ev, eo, hs]; exact (known_spec ..).2
  have g : (asked z.H ((A.folded list Q).agg ((A.folded list Q).shown ((A.folded list Q).st z)) z.r σ)).length ≤
      (asked (A.down z).H (A.agg (A.shown ((A.setup z.ω.1).run z.ω.2)) z.r σ)).length := (known_spec ..).2
  rw [hs] at h1 h2 h6
  refine ⟨⟨by rw [eo]; exact h1, by rw [ev, eo, (known_spec ..).1]; exact h2⟩, ?_, v.trans h4, by rw [eo]; exact h5,
    by rw [eo]; exact h6⟩
  have z0 : (asked z.H ((A.folded list Q).setup z.ω)).length = 0 := rfl
  simp only [trace, List.length_append, hs] at h3 ⊢
  have : (asked (A.down z).H (A.agg (A.shown ((A.setup z.ω.1).run z.ω.2)) (A.down z).r σ)).length =
    (asked (A.down z).H (A.agg (A.shown ((A.setup z.ω.1).run z.ω.2)) z.r σ)).length := rfl
  omega

theorem framed_down {j : Fin N} (h : (A.folded list Q).Framed G pick j z) (hA : ¬ A.Ahead G Q z) :
    (A.listed (list (A.st (A.down z)))).Framed G pick j (A.down z) := by
  rw [st_down]
  obtain ⟨s, h1, h2, h3, h4⟩ := h
  have hQ : (A.early z).length ≤ Q := by
    by_contra hq
    have : ∀ a, (A.folded list Q).ver (((A.folded list Q).setup z.ω).run z.H) a = .ret false := fun a => if_neg hq
    rw [this] at h3; cases h3
  have hn : ∀ j i, G.commit (A.key z.ω.1 j) (z.ys j i) ∉ (A.early z).map Prod.snd := fun j i m => hA ⟨hQ, j, i, m⟩
  have e : (A.folded list Q).sigs G z = (A.listed (list ((A.setup z.ω.1).run z.ω.2))).sigs G (A.down z) :=
    funext fun j => A.sign_down G z hn j _
  have hs : (A.setup (A.down z).ω).run (A.down z).H = (A.setup z.ω.1).run z.ω.2 := A.st_down z
  obtain ⟨i, -, hp, -⟩ := G.sign_some h1
  have hx : ((A.folded list Q).mu z.ω j, G.point (G.pub ((A.folded list Q).key z.ω j)) s) ∉ A.early z := fun m =>
    hn j i (by have := List.mem_map_of_mem (f := Prod.snd) m; exact hp ▸ this)
  have ev : ∀ a, (A.folded list Q).ver (((A.folded list Q).setup z.ω).run z.H) a =
      known (A.early z) z.ω.2 (A.ver ((A.setup z.ω.1).run z.ω.2) a) := fun a => if_pos hQ
  have eo : ∀ σ H', ((A.folded list Q).agg ((A.folded list Q).shown (((A.folded list Q).setup z.ω).run z.H)) z.r σ).run H' =
      (A.agg (A.shown ((A.setup z.ω.1).run z.ω.2)) z.r σ).run (mix (A.early z) z.ω.2 H') := fun _ _ => (known_spec ..).1
  rw [ev, (known_spec ..).1] at h3
  rw [eo, e] at h3 h4
  rw [mix_update hx] at h3 h4
  refine ⟨s, (A.sign_down G z hn j _).symm.trans h1, h2, ?_, ?_⟩
  · simp only [hs]; exact h3
  · simp only [hs]; exact h4

variable [Fintype Y] [Fintype F] [Nonempty Y] [Nonempty F]

theorem Pr_down (E : Coins A.Ω (D × W) C A.R Y F N L → Prop) :
    (Pr fun z : Coins (A.Ω × (D × W → C)) (D × W) C A.R Y F N L => E (A.down z)) = Pr E := by
  let l : Lens (Coins (A.Ω × (D × W → C)) (D × W) C A.R Y F N L) (Coins A.Ω (D × W) C A.R Y F N L) :=
    ⟨fun z => ⟨z.ω.1, z.ω.2, z.r, z.ys, z.f⟩, fun z b => ⟨(b.ω, b.H), z.H, b.r, b.ys, b.f⟩, fun _ _ => rfl, fun _ => rfl,
      fun _ _ _ => rfl⟩
  let Φ : Coins (A.Ω × (D × W → C)) (D × W) C A.R Y F N L → Coins (A.Ω × (D × W → C)) (D × W) C A.R Y F N L := fun z =>
    ⟨(z.ω.1, mix (A.early z) z.ω.2 z.H), mix (A.early z) z.H z.ω.2, z.r, z.ys, z.f⟩
  have hΦ : Involutive Φ := fun z => by
    have he : A.early (Φ z) = A.early z := (mix_own ..).2
    have h1 : mix (A.early z) (mix (A.early z) z.ω.2 z.H) (mix (A.early z) z.H z.ω.2) = z.ω.2 := by
      funext x; by_cases h : x ∈ A.early z <;> simp [mix, h]
    have h2 : mix (A.early z) (mix (A.early z) z.H z.ω.2) (mix (A.early z) z.ω.2 z.H) = z.H := by
      funext x; by_cases h : x ∈ A.early z <;> simp [mix, h]
    show (⟨(z.ω.1, mix (A.early (Φ z)) _ _), mix (A.early (Φ z)) _ _, z.r, z.ys, z.f⟩ : Coins ..) = z
    rw [he]
    simp only [Φ, h1, h2]
  rw [← l.Pr_get E, ← Pr_bij hΦ.bijective fun z => E (l.get z)]
  rfl

theorem Pr_ahead {m β : ℝ} (hm : 0 ≤ m) (h : A.Spread G m β) :
    (Pr fun z : Coins (A.Ω × (D × W → C)) (D × W) C A.R Y F N L => A.Ahead G Q z) ≤ N * (L * β + L * Q * m) := by
  have one : ∀ j i, (Pr fun z : Coins (A.Ω × (D × W → C)) (D × W) C A.R Y F N L => (A.early z).length ≤ Q ∧
      G.commit (A.key z.ω.1 j) (z.ys j i) ∈ (A.early z).map Prod.snd) ≤ β + Q * m := fun j i => by
    have h1 : (Pr fun z : Coins (A.Ω × (D × W → C)) (D × W) C A.R Y F N L =>
        m < G.mass (A.key z.ω.1 j) (G.commit (A.key z.ω.1 j) (z.ys j i))) ≤ β :=
      (((Coins.worldNonce j i).comp Lens.fst.beside).Pr_get fun p : A.Ω × Y =>
        m < G.mass (A.key p.1 j) (G.commit (A.key p.1 j) p.2)).le.trans (h j)
    have h2 : (Pr fun z : Coins (A.Ω × (D × W → C)) (D × W) C A.R Y F N L => (A.early z).length ≤ Q ∧
        G.commit (A.key z.ω.1 j) (z.ys j i) ∈ (A.early z).map Prod.snd ∧
        G.mass (A.key z.ω.1 j) (G.commit (A.key z.ω.1 j) (z.ys j i)) ≤ m) ≤ Q * m :=
      (Coins.nonce j i).Pr_le fun z => by
        by_cases hq : (A.early z).length ≤ Q
        · have c : ((((A.early z).map Prod.snd).toFinset.card : ℕ) : ℝ) ≤ Q := by
            exact_mod_cast (List.toFinset_card_le _).trans ((List.length_map _).trans_le hq)
          refine (Pr_mono fun y hy => ?_).trans ((G.Pr_light (A.key z.ω.1 j) ((A.early z).map Prod.snd).toFinset hm).trans
            (mul_le_mul_of_nonneg_right c hm))
          obtain ⟨-, a, b⟩ := hy
          simp only [Coins.nonce, update_self] at a b
          exact ⟨List.mem_toFinset.2 a, b⟩
        · exact (Pr_mono (F := fun _ => False) fun y hy => hq hy.1).trans (Pr_false.trans_le (by positivity))
    exact (Pr_mono fun z hz => (lt_or_ge _ _).imp_right fun l => ⟨hz.1, hz.2, l⟩).trans ((Pr_or _ _).trans (add_le_add h1 h2))
  calc _ ≤ Pr fun z : Coins (A.Ω × (D × W → C)) (D × W) C A.R Y F N L => ∃ j i, (A.early z).length ≤ Q ∧
        G.commit (A.key z.ω.1 j) (z.ys j i) ∈ (A.early z).map Prod.snd := Pr_mono fun z ⟨a, j, i, b⟩ => ⟨j, i, a, b⟩
    _ ≤ ∑ _j : Fin N, ∑ _i : Fin L, (β + Q * m) :=
        (Pr_exists_fin _).trans (sum_le_sum fun j _ => (Pr_exists_fin _).trans (sum_le_sum fun i _ => one j i))
    _ = _ := by simp; ring

theorem sound_folded {T QV len : ℕ} {δ ε m β : ℝ} (hm : 0 ≤ m) (hE : A.Spread G m β)
    (h : A.SoundAfter G pick list L T Q QV len δ ε) :
    (A.folded list Q).Sound G pick L T Q QV len (δ + N * (L * β + L * Q * m)) (ε + N * (L * β + L * Q * m)) := by
  have b := A.Pr_ahead G (F := F) (L := L) Q hm hE
  refine ⟨?_, fun j => ?_⟩
  · have c := h.complete
    rw [← A.Pr_down] at c
    have := c.trans ((Pr_mono fun z hz => (Classical.em (A.Ahead G Q z)).symm.imp_left
      (A.succeeds_folded G list Q z hz)).trans ((Pr_or _ _).trans (add_le_add le_rfl b)))
    exact le_trans (by linarith) (sub_le_iff_le_add.2 this)
  · have c := h.unframed j
    rw [← A.Pr_down] at c
    exact (Pr_mono fun z hz => (Classical.em (A.Ahead G Q z)).symm.imp_left (A.framed_down G pick list Q z hz)).trans
      ((Pr_or _ _).trans (add_le_add c b))
end Scheme

theorem size_after : SizeAfter := by
  intro K P Y W C S M D F _ _ _ _ _ _ _ _ N G A pick list L T Q QV len δ ε κ ν m β b β' hT hm hb hS hD hF hE hR ζ p hp
  refine size_of_returns G (A.folded list Q) pick L T Q QV len _ _ κ ν m β b β' hT hm hb
    (A.sound_folded G pick list Q hm hE hS) ⟨hD, fun j guess => ?_⟩ (fun j => ?_) (fun j => ?_) hp
  · let l : Lens ((A.Ω × (D × W → C)) × F) (A.Ω × F) := Lens.fst.beside
    exact l.Pr_le fun z => hF j fun ω => guess (ω, z.1.2)
  · let l : Lens ((A.Ω × (D × W → C)) × Y) (A.Ω × Y) := Lens.fst.beside
    exact Pr_mono_inst ((l.Pr_get fun p => m < G.mass (A.key p.1 j) (G.commit (A.key p.1 j) p.2)).le.trans (hE j))
      fun _ h => h
  · let l : Lens (((A.Ω × (D × W → C)) × (W → C)) × (Fin L → Y)) ((A.Ω × (W → C)) × (Fin L → Y)) := Lens.fst.beside.beside
    exact Pr_mono_inst ((l.Pr_get fun p => ∃ s, G.sign (A.key p.1.1 j) p.1.2 p.2 = some s ∧
      b < G.returns L (A.key p.1.1 j) p.1.2 (G.point (G.pub (A.key p.1.1 j)) s)).le.trans (hR j)) fun _ h => h
end LowerBounds.Aggregate
