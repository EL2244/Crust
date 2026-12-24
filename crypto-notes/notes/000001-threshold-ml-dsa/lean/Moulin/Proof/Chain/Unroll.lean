import Moulin.Proof.Chain.PlantAll
import Moulin.Proof.Chain.SpecUnroll
import Moulin.Proof.Signer.Engine.WholeCredit
open Common.Hop Quantum
noncomputable section
namespace Moulin.Proof.Unroll
open Classical Function Shared.Games Common Quantum
open Common (Layer onBelow)
open Common.Hop (Tools Ends Weigh)
open Shared.Gauss.Top
variable {I Q α I' Q' α' I'' Q'' α'' T U Y β γ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Y → Type} {S : Regs}

variable {ok : ∀ y, V y → Prop}
def sub (ok : ∀ y, V y → Prop) (y : Y) : Prog Y (fun y => {v // ok y v}) (V y) := .ask y fun r => .ret r.1
def narrowed (ok : ∀ y, V y → Prop) : _root_.Quantum.Tree S Y V β → _root_.Quantum.Tree S Y (fun y => {v // ok y v}) β
  | .ret a => .ret a
  | .draw p k => .draw p fun b => narrowed ok (k b)
  | .ask y k => .ask y fun r => narrowed ok (k r.1)
  | .act m op k => .act m op fun i => narrowed ok (k i)
  | .layer l f k => .layer l (fun x => (f x).via (sub ok)) (narrowed ok k)
theorem narrowed_skel (t : _root_.Quantum.Tree S Y V β) : (narrowed ok t).skel = t.skel.via (sub ok) := by
  induction t with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask y k ih => exact congrArg (Prog.ask y) (funext fun r => ih r.1)
  | act m op k ih => exact congrArg (Prog.draw _) (funext ih)
  | layer l f k ih => exact ih
theorem narrowed_shadow (t : _root_.Quantum.Tree S Y V β) (ψ) : (narrowed ok t).shadow ψ = (t.shadow ψ).via (sub ok) := by
  induction t generalizing ψ with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b ψ)
  | ask y k ih => exact congrArg (Prog.ask y) (funext fun r => ih r.1 ψ)
  | act m op k ih => exact congrArg (Prog.draw _) (funext fun i => ih i _)
  | layer l f k ih =>
    show every _ >>= _ = Prog.via _ (every f >>= _)
    rw [Hop.via_bind, every, every, Hop.via_map, Shared.Gauss.Core.via_each']
    exact congrArg _ (funext fun v => ih _)
theorem narrowed_caps {t : _root_.Quantum.Tree S Y V β} {p p'} {q d} (h : t.Caps (fun _ => false) p q d 0) (u : ∀ f, p f → p' (f.via (sub ok))) :
    (narrowed ok t).Caps (fun _ => false) p' q d 0 := by
  induction t generalizing q d with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih => exact ⟨le_rfl, fun r => ih r.1 (h.2 r.1)⟩
  | act m op k ih => exact ⟨h.1, fun i => ih i (h.2 i)⟩
  | layer l f k ih => exact ⟨fun x => u _ (h.1 x), h.2.1, h.2.2.1, ih h.2.2.2⟩
theorem plain_sub {c : Y → Bool} {p : Prog Y V β} {n} (h : Law.Plain c p n) : Law.Plain c (p.via (sub ok)) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact h
  | ask y k ih => exact ⟨h.1, h.2.1, fun r => ih r.1 (h.2.2 r.1)⟩
theorem calls_sub {c : Y → Bool} {p : Prog Y V β} {n} (h : Law.Calls c p n) : Law.Calls c (p.via (sub ok)) n :=
  one_mul n ▸ calls_via (k := 1) h fun _ => ⟨(one_mul _).ge, fun _ => trivial⟩
theorem plain_on {c c' : Y → Bool} {p : Prog Y V β} {n} (h : Law.Plain c p n) (i : ∀ y, ¬ Law.Calls (fun x => decide (x = y)) p 0 → c' y) :
    Law.Plain c' p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact h
  | ask y k ih => exact ⟨i y fun e => by simpa using e.1, h.2.1, fun r => ih r (h.2.2 r) fun z e => i z fun g => e (by simpa using g.2 r)⟩
theorem plain_called {c : Y → Bool} {p : Prog Y V β} {n y} (h : Law.Plain c p n) (e : ¬ Law.Calls (fun x => decide (x = y)) p 0) : c y := by
  induction p generalizing n with
  | ret a => exact (e trivial).elim
  | draw q k ih => exact h.elim
  | ask z k ih =>
    by_contra u
    have n : z ≠ y := fun g => u (g ▸ h.1)
    exact e ⟨by simp [n], fun r => by simpa [n] using not_not.1 fun g => u (ih r (h.2.2 r) g)⟩

variable {L : Layer I R α I' R' α'} {o : Q → Bool} {o' : Q' → Bool} {data : L.σ → T} {fits : T → Prop} {c : ℕ → ℕ} {w e k : ℕ}
theorem kept_laws (μ) : ∃ ν : ∀ y, PMF (Kept L y), (fun y => (ν y).map Subtype.val) = laws μ L.ν := by
  refine ⟨fun | .inl y => (μ y).map (⟨·, trivial⟩) | .inr z => onSupport (L.ν z), funext fun | .inl y => ?_ | .inr z => ?_⟩
  · exact (PMF.map_comp ..).trans (PMF.map_id _)
  · ext b
    show ((onSupport (L.ν z)).map Subtype.val) b = L.ν z b
    rw [PMF.map_apply]
    by_cases h : b ∈ (L.ν z).support
    · rw [tsum_eq_single ⟨b, h⟩ fun a ne => if_neg fun t => ne (Subtype.ext t.symm), if_pos rfl]; rfl
    · rw [(PMF.apply_eq_zero_iff _ _).2 h]; exact ENNReal.tsum_eq_zero.2 fun a => if_neg fun t : b = a.1 => h (t ▸ a.2)
theorem _root_.Shared.Gauss.Top.Owed.unrolls (h : Owed L o o' data fits c w e) (hU : Fits L o U) (hc : c 1 < k) (hk : 2 ≤ k)
    (one : c (k + 1) < 2 * (k + 1)) : Unrolls L o o' data fits k (w + e) := by
  obtain ⟨ans, Inv, φ, r, u, f⟩ := h
  have pl (s x) (hx : o x) := Pass.weigh_plain (r.weigh (data s) x 1 hx)
  have mk (y) : Called L o y → Sum.elim o' (fun _ => true) y = true := fun ⟨x, s, hx, n⟩ =>
    plain_called (pl s x hx) fun g => n (by rw [r.host s x hx]; exact Law.calls_map.2 g)
  refine ⟨⟨U, hU⟩, mk, kept_laws, ans, c, hc, r, fun t x hx => weigh_once (r.weigh t x _ hx) one, fun i A q d n enc side inj hA => ?_⟩
  have count {B : I → Prog Q R α} {N} (hN : Sends o B N) : (L.wrap fits ans data i).Counted o o' B ((w + e) * (N + 2)) :=
    Made.spends_up (u.first i) (by nlinarith) fun y j hy l => u.own f i hy.1 (hN y.1) (by
      have := hy.2; rw [Nat.mul_add] at l; omega)
  let P := A.wrap (L.wrap fits ans data i)
  have m : P.Meets (fun _ => false) (fun g => ∃ (γ : Type) (p : Prog _ _ γ) (b : γ → A.S.V), g = b <$> p ∧
      Law.Plain (decide <| Called L o ·) p (c 1)) q d 0 :=
    wrap_meets (L.wrap fits ans data i) hA fun g t ⟨x, hx, eq⟩ => ⟨_, ans (data t) x, enc x, by
      subst eq
      show Prod.fst <$> (L.host x t).bind _ = _
      rw [r.host t x hx]; exact (Law.bind_assoc ..).trans ((Law.bind_assoc ..).trans rfl),
      plain_on (pl t x hx) fun y n => decide_eq_true ⟨x, t, hx, fun g => n (by rw [r.host t x hx] at g; exact Law.calls_map.1 g)⟩⟩
  obtain ⟨B, eq, h1, h2, h3, h4⟩ := unrollLast _ _ _ _ ⟨P.S, P.start, fun j => narrowed (Held L) (P.tree j)⟩ (decide <| Called L o ·)
    (fun _ => false) k q d 0 side hk (fun y hy => inj y (of_decide_eq_true hy)) m.1 fun j => narrowed_caps (m.2 j)
      fun _ ⟨_, p, b, g, a⟩ => (congrArg (Hop.Ends _ side · k) ((congrArg (Prog.via (sub (Held L))) g).trans (Hop.via_map ..))).mpr
        (ends_plain _ (plain_sub a) hc)
  have h3' : Alike (B.tree ()).skel ((P.tree ()).skel.via (kept L)) := narrowed_skel (ok := Held L) (P.tree ()) ▸ h3 ()
  have still (σ : Type) (host : ∀ y, σ → PMF (Kept L y × σ)) (t) (p : Still (Sum.elim o' fun _ => true) host) :
      lawWith host (B.shadow ()) t = lawWith host ((P.shadow ()).via (kept L)) t :=
    (h4 () σ host t fun y z hy => p y z (mk y (of_decide_eq_true hy))).trans (congrArg (lawWith host · t) (narrowed_shadow ..))
  refine ⟨B, eq, ⟨h1, h2⟩, h3', fun N hN => (h3'.calls_iff _).2 (calls_sub ?_), still, fun ν K => ?_⟩
  swap
  · refine Eq.trans (lazy_of_fixed Hop.tools.tables ν (p' := (P.shadow () >>= K).via (kept L)) fun g => ?_) (DFunLike.congr_fun
      (Hop.tools.tables.1 _ _ _ _ _ _ ν id (fun _ => Subtype.val) (P.shadow () >>= K) injective_id fun _ => rfl) true)
    refine Eq.trans ?_ (congrArg (fixed g) (Hop.via_bind (kept L) (P.shadow ()) K)).symm
    exact (fixed_bind ..).trans (.trans (congrArg (PMF.bind · _) ((fixed_eq_lawWith g _).trans (.trans
      (congrArg (PMF.map _) (still _ _ _ fun y _ _ => ⟨g y, rfl⟩)) (fixed_eq_lawWith g _).symm))) (fixed_bind ..).symm)
  refine (congrArg (Law.Calls _ · _) ((skel_after _ _).trans (congrArg (Prog.bind (L.first i))
    (funext fun y => skel_served L.host L.last (A.tree y.1) y.2)))).mpr ?_
  refine Law.calls_bind.2 ((((count hN).imp fun _ _ => mine_of_own).add _).imp fun y j ⟨l, p, g⟩ => g ▸ ?_)
  exact mine_calls (fun x t hx => ⟨_, r.host t x hx, Law.calls_mono (pl t x hx).calls hc.le⟩) p (hA.2 y.1).skel
theorem roomy : Roomy := fun I Q α I' Q' α' U W R R' L o seen _ ⟨a⟩ ⟨x, hx⟩ ⟨_, hU⟩ _ hW => by
  let n := Nat.card (Option (U ⊕ W))
  have : NeZero n := ⟨Nat.card_pos.ne'⟩
  obtain ⟨g⟩ : Nonempty (U ⊕ W ↪ ZMod n) := by
    have := Fintype.ofFinite (U ⊕ W)
    exact Function.Embedding.nonempty_of_card_le (by rw [ZMod.card, ← Nat.card_eq_fintype_card]; simp [n])
  let enc (y : Q) (r : R y) : ZMod n := if h : o y ∧ seen y r then g (.inr ((hW y h.1).some ⟨r, h.2⟩)) else 0
  let A : Attacker I Q R α := ⟨{ X := Unit, V := ZMod n, W := Unit, K := 1 }, fun z => if z = (fun _ => (), fun _ => 0, ()) then 1 else 0,
    fun _ => .layer {0} (fun _ => .ask x fun r => .ret (enc x r)) (.ret a)⟩
  have m : mass A.start = 1 := by
    refine (Finset.sum_eq_single ((fun _ => (), fun _ => 0, ()) : A.S.Basis) (fun z _ h => ?_)
      fun h => (h (Finset.mem_univ _)).elim).trans ?_
    · rw [show A.start z = 0 from if_neg h]; simp
    · rw [show A.start _ = 1 from if_pos rfl]; simp
  refine ⟨A, enc, fun y v => if h : Called L o y then g (.inl ((hU y h).some v)) else 0,
    fun y h v hv v' hv' u => congrArg Subtype.val ((hW y h).some.injective (Sum.inr_injective (g.injective
      ((dif_pos (And.intro h hv)).symm.trans (u.trans (dif_pos (And.intro h hv'))))))), fun y h v v' u => ?_,
    ⟨m, fun _ => ⟨fun _ => ⟨x, hx, rfl⟩, le_rfl, le_rfl, trivial⟩⟩, fun h => Nat.not_succ_le_zero 0 (h.2 (Classical.arbitrary _)).2.1,
    fun _ => trivial⟩
  simp only [dif_pos h] at u
  exact (hU y h).some.injective (Sum.inl_injective (g.injective u))

def Small (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) (U : Type) : Prop := ∀ x s, o x →
  Law.Calls (Sum.elim (!o' ·) fun z => decide (IsEmpty (Kept L (.inr z) ↪ U))) (L.host x s) 0
theorem Small.within [Finite U] (h : Small L o o' U) (a : ∀ y, o' y → Nonempty (R' y ↪ U)) : Fits L o U := by
  refine ⟨inferInstance, fun y ⟨x, s, hx, n⟩ => ?_⟩
  by_contra g
  refine n (calls_mark (fun z e => ?_) (h x s hx))
  obtain rfl : z = y := by simpa using e
  rcases z with z | z
  · exact Bool.not_eq_true' _ ▸ Bool.eq_false_iff.2 fun b => g ((a z b).map (Function.Embedding.subtype _).trans)
  · exact decide_eq_true (not_nonempty_iff.1 g)
theorem weigh_marks {Z : Type} {W : Z → Type} {p : Prog (Q' ⊕ Z) (Two R' W) β} {j n} {d : Z → Bool} (h : Weigh o' j p n)
    (a : n = 0 ∨ ∀ z, d z = false) : Law.Calls (Sum.elim (!o' ·) d) p 0 := by
  induction p generalizing n with
  | ret b => trivial
  | draw q f ih => exact h.elim
  | ask y f ih =>
    rcases y with y | z
    · exact ⟨by simp [h.1], fun r => by simpa using ih r (h.2.2 r) (a.imp_left fun e => by omega)⟩
    · obtain e | e := a
      · exact absurd h.1 (by omega)
      · exact ⟨by simp [e], fun r => by simpa using ih r (h.2 r) (.inr e)⟩
theorem small_zero (p : L.Profile o o' c) (z : c 0 = 0) : Small L o o' U := fun x s hx =>
  let ⟨_, e, a⟩ := p x s hx; e ▸ Law.calls_map.2 (weigh_marks (a 0) (.inl z))
theorem small_all (p : L.Profile o o' c) (z : ∀ z, Nonempty (Kept L (.inr z) ↪ U)) : Small L o o' U := fun x s hx =>
  let ⟨_, e, a⟩ := p x s hx; e ▸ Law.calls_map.2 (weigh_marks (a 0) (.inr fun y => decide_eq_false (not_isEmpty_iff.2 (z y))))
theorem kept_of {z : L.Z} (g : L.V z ↪ U) : Nonempty (Kept L (.inr z) ↪ U) := ⟨(Function.Embedding.subtype _).trans g⟩
theorem serve_none {σ : Type} {d : Q → Bool} {d' : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, ¬ d x → Law.Calls d' (h x s) 0) {p : Prog Q R β} (u : Law.Calls d p 0) (s) : Law.Calls d' (p.serve h s) 0 := by
  induction p generalizing s with
  | ret b => trivial
  | draw q f ih => exact fun b hb => ih b (u b hb) s
  | ask x f ih =>
    exact calls_add (n := 0) (m := 0) (hh x s fun e => by simpa [e] using u.1) fun r => ih r.1 (by simpa using u.2 r.1) r.2
theorem Small.comp {L' : Layer I' R' α' I'' R'' α''} {o'' : Q'' → Bool} (h : Small L o o' U) (h' : Small L' o' o'' U) :
    Small (L.comp L') o o'' U := fun x s hx => by
  refine Law.calls_map.2 (serve_none (fun y t n => ?_) (h x s.1 hx) _)
  rcases y with y | z
  · exact Chain.Wide.calls_right (calls_mark (fun | .inl _, e => e | .inr _, e => e) (h' y t (by simpa using n)))
  · exact ⟨Nat.le_of_eq (congrArg Bool.toNat (Bool.eq_false_iff.2 n)), fun _ => trivial⟩
theorem small_none (L : Layer I R α I' R' α') (o') : Small L (fun _ => false) o' U := nofun
theorem _root_.Common.Hop.ShapedAbove.profile (tl : Tools) {m j adds} (h : ShapedAbove L o o' data fits c w m j adds) : L.Profile o o' c :=
  let ⟨_, _, r, _⟩ := h; (tl.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1
end Moulin.Proof.Unroll
