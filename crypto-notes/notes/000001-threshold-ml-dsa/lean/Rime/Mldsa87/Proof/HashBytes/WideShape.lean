import Rime.Mldsa87.Proof.GainsPass
import Rime.Mldsa87.Proof.HashBytes.WidePlan
import Rime.Mldsa87.Proof.HashBytes.WideShapeBase
import Rime.Mldsa87.Proof.KeyGeneration.EndShapeTop
import Rime.Proof.Bound.Bound
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Wide
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Bound
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ}
theorem width_two (G : Setting) : 2 ≤ width G := le_max_left ..
def plantedAns (C' : PieceSet G) (ld : Party G) (d : Data G × Patch) : (x : Ask (Plain (T := T))) →
    Prog (Dealt.Call T ⊕ Spot ⊕ Empty ⊕ Ora T ⊕ Cell G) (Two Dealt.Call.Reply (Side T)) (x.Reply Call.Reply)
  | .x p => if p.1 = d.1.rho₀ then .ret (d.2 p.2.1 p.2.2) else .ask (.inr (.inl p)) fun u => .ret u.1
  | .send c _ => (readsOf C' ld d.1 c).via (streamed d.1.rho₀)
theorem planted_send (d : Data G × Patch) (z : Ora T) (h) :
    plantedAns C' ld d (.send (.ora z) h) = right (V₀ := fun _ : Spot => Full) (readsOf C' ld d.1 (.ora z)) := via_off (off_reads d.1 z h)
theorem planted_reads {r : ℕ} (h : (toDealt T C' ld r).Reads Call.isOra Dealt.Call.isOra (·.2.1.data) (readsOf C' ld) (max · (width G))) :
    (planted T C' ld r).Reads mark Dealt.Call.isOra stored (plantedAns C' ld) (max · (width G)) := by
  refine ⟨fun s x e => ?_, fun t x k e => ?_⟩
  · cases x with
    | x p =>
      show (if p.1 = s.1.2.1.rho₀ then _ else _) = _ <$> (if p.1 = s.1.2.1.rho₀ then _ else _)
      split_ifs <;> rfl
    | send c _ =>
      refine (congrArg (fun q => _ <$> Prog.via _ q) (h.host s.1 c e)).trans ?_
      exact (congrArg (_ <$> ·) (Hop.via_map ..)).trans (Functor.map_map ..)
  · cases x with
    | x p =>
      unfold plantedAns; dsimp only; split_ifs
      exacts [trivial, ⟨le_max_of_le_right ((by omega : 1 ≤ 2).trans (width_two G)), fun _ => trivial⟩]
    | send c u =>
      cases c
      case ora z => rw [planted_send]; exact Shape.weigh_right (h.weigh t.1 _ k e)
      all_goals cases e
theorem leads_planted (tl : Tools) (h : Keygen.Fit T C' ld w) (r : ℕ) (j : ℕ) :
    ShapedAbove (planted T C' ld r) mark Dealt.Call.isOra stored (·.1.Fits ld) (max · (width G))
      (56 * (work G w * (work G w + width G + 1) + 1)) 1 j False := by
  obtain ⟨a, Inv, b, c, -, d⟩ := Shape.profiled tl G T C' ld w r h
  have c' := planted_steps 1 (fun _ => le_rfl) (streamed_all _) c
  rw [show 1 * 56 + 56 * (work G w * (work G w + width G + 1)) = 56 * (work G w * (work G w + width G + 1) + 1) by ring] at c'
  exact ⟨_, (Inv ·.1), planted_reads a, c', planted_steps 0 (fun _ => le_rfl) (streamed_below _) d, fun s => b s.1, False.elim⟩
section
variable {I Q α : Type} {R : Q → Type} {o : Q → Bool} {ok : Q → Prop} {ask : Key → Q} {rd : (rho : Key) → R (ask rho) → Mat}
def narrowAns (ask : Key → Q) (rd : (rho : Key) → R (ask rho) → Mat) (_ : Unit) : (x : Ask ok) → Prog (Q ⊕ Spot) (Two R fun _ => Full) (x.Reply R)
  | .x p => .ask (.inl (ask p.1)) fun A => .ask (.inr p) fun u => .ret (fill (ntt (rd p.1 A p.2.1 p.2.2)) u.1)
  | .send c _ => .ask (.inl c) .ret
theorem narrow_reads (h : ∀ rho, o (ask rho)) : (narrow I R α ok ask rd).Reads (Ask.isOra o) o (fun _ => ()) (narrowAns ask rd) (· + 1) :=
  ⟨fun _ x _ => by cases x <;> rfl, fun _ x k e => by
    cases x with
    | x p => exact ⟨h _, by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩
    | send c _ => exact ⟨e, by omega, fun _ => trivial⟩⟩
theorem narrow_steps (c : Q ⊕ Spot → Bool) (n : ℕ) (e : ∀ x, ¬ o x → (c (.inl x)).toNat ≤ n) :
    (narrow I R α ok ask rd).Steps (Ask.isOra o) c (fun _ => True) n :=
  ⟨fun _ => trivial, fun | .x _, _, u, _ => (u rfl).elim | .send y _, _, u, _ => ⟨e y u, fun _ => trivial⟩, fun _ _ _ => trivial⟩
theorem forwards (tl : Tools) {I' Q' α' D : Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o' : Q' → Bool} {data : L.σ → D} {ans c}
    (ne : Nonempty L.σ) (p : L.Reads o o' data ans c) (s : L.Steps o (onBelow o') (fun _ => True) 0)
    (f : ∀ i, Law.Calls (onBelow (!o' ·)) (L.first i) 0) (g : ∀ x s, ¬ o x → Law.Calls (onBelow (!o' ·)) (L.host x s) 1)
    (l : ∀ a s, Law.Calls (onBelow (!o' ·)) (L.last a s) 0) {A} {v : Gains} {N} (b : v.Bounds o A) (n : Sends o A N) :
    (v.under c 0).Bounds o' (L.run A) ∧ Sends o' (L.run A) N := by
  have P := tl.passes _ _ _ _ _ _ _ _ L o o' c (tl.solves _ _ _ _ _ _ _ _ _ L o o' data ans c p).1
  refine ⟨P.1 ne A v _ (by simpa using (tl.owns _ _ _ _ _ _ _ _ L o _ A N n).1 _ 0 s) b,
    P.2.1 A _ ((tl.owns _ _ _ _ _ _ _ _ L o _ A N n).2.1 (fun _ m => m) N ⟨fun i => ?_, fun x s m e => ?_, fun a s m => Law.calls_mono (l a s) (Nat.zero_le _)⟩)⟩
  · exact Law.spends_of_calls (f i) (Nat.zero_le _) fun _ _ u => by omega
  · exact Law.spends_of_calls (g x s e) (by omega) fun _ _ u => by omega
end
variable (C : Whole.Coding T) (whole : Bool)
def wideAns (_ : Unit) (x : Ask (Bare C)) := Prod.fst <$> (toWide C whole).host x ()
theorem wide_reads : (toWide C whole).Reads (hashes C) mark (fun _ => ()) (wideAns C whole) (weight whole) := by
  refine ⟨fun _ x _ => ?_, fun _ x k e => ?_⟩
  · rcases x with p | ⟨(y | rho) | x, h⟩
    · rfl
    · cases whole <;> rfl
    · exact (h rho rfl).elim
    · rfl
  · rcases x with p | ⟨(y | rho) | x, h⟩
    · exact ⟨rfl, by cases whole <;> simp [weight], fun _ => trivial⟩
    · cases whole
      · exact ⟨rfl, le_rfl, fun _ => trivial⟩
      · exact ⟨rfl, by simp [weight], fun _ => ⟨by simp [weight], fun _ => trivial⟩⟩
    · exact (h rho rfl).elim
    · exact nomatch e
theorem wide_steps : (toWide C whole).Steps (hashes C) (onBelow mark) (fun _ => True) 0 := by
  refine ⟨fun _ => trivial, fun x s u _ => ?_, fun _ _ _ => trivial⟩
  rcases x with p | ⟨(y | rho) | ⟨x, f⟩, h⟩
  · exact (u rfl).elim
  · exact (u rfl).elim
  · exact (u rfl).elim
  · cases x <;> first | exact f.elim | exact ⟨le_rfl, fun _ => trivial⟩
theorem wide_sends (x : Ask (Bare C)) (s : Unit) (u : ¬ hashes C x) :
    Law.Calls (onBelow (!mark ·)) ((toWide C whole).host x s) 1 := by
  rcases x with p | ⟨(y | rho) | ⟨x, f⟩, h⟩
  exacts [(u rfl).elim, (u rfl).elim, (u rfl).elim, ⟨Bool.toNat_le _, fun _ => trivial⟩]
theorem planted_ne (r : ℕ) : Nonempty (planted T C' ld r).σ := ⟨((⟨fun _ => none, none, [], [], [], none, none, [], fun _ => T.empty, []⟩,
  Data.box T ⟨0, 0, 0, none, none, [], none, none⟩, fun _ => (G.W.identity.gen 0).1), 0)⟩
theorem passing (tl : Tools) : Passing := by
  intro G T
  refine ⟨fun C whole A v g N n => ?_, fun A v N n => ?_, fun C' ld w r A v g N f n => ?_⟩
  · have F := fun b => forwards tl ⟨()⟩ (wide_reads C whole) (wide_steps C whole) (fun _ => trivial) (wide_sends C whole)
      (fun _ _ => trivial) (v := v) b n
    have M := Rime.More.through _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A g (wide_reads C whole) (wide_steps C whole) ⟨()⟩ n
    simp only [zero_mul] at M
    have P := tl.passes _ _ _ _ _ _ _ _ (toWide C whole) (hashes C) mark _ (tl.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (wide_reads C whole)).1
    refine ⟨P.2.1 A N ((tl.owns _ _ _ _ _ _ _ _ _ _ _ A N n).2.1 (fun _ m => m) N ⟨fun _ => le_rfl, fun x s m o => ?_, fun _ _ _ => trivial⟩),
      fun b => (F b).1, M.1, M.2 ⟨2, by cases whole <;> simp [weight]⟩⟩
    exact Law.spends_of_calls (wide_sends C whole x s o) (by omega) fun _ _ u => by omega
  · have P := tl.passes _ _ _ _ _ _ _ _ (toMat T) mark Call.isOra _ (tl.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (narrow_reads fun _ => rfl)).1
    refine ⟨P.2.1 A N ((tl.owns _ _ _ _ _ _ _ _ _ _ _ A N n).2.1 (fun _ m => m) N ⟨fun _ => le_rfl, fun x s m o => ?_, fun _ _ _ => trivial⟩),
      fun b => (forwards tl ⟨()⟩ (narrow_reads fun _ => rfl)
      (narrow_steps _ _ fun x e => by show (Call.isOra x).toNat ≤ 0; simp [e]) (fun _ => trivial)
      (fun | .x _, _, u => (u rfl).elim | .send y _, _, u => ⟨Bool.toNat_le _, fun _ => trivial⟩) (fun _ _ => trivial) b n).1⟩
    rcases x with p | ⟨y, _⟩
    · exact (o rfl).elim
    · exact Law.spends_of_calls (⟨Bool.toNat_le _, fun _ => trivial⟩ : Law.Calls (onBelow (!Call.isOra ·)) ((toMat T).host (.send y _) s) 1)
        (by omega) fun _ _ u => by omega
  · obtain ⟨a, Inv, -, -, s, s'⟩ := Shape.profiled tl G T C' ld w r f
    have st := planted_steps 0 (fun _ => le_rfl) (streamed_below _) s
    have st' := planted_steps 0 (fun _ => le_rfl) (streamed_below _) s'
    simp only [zero_mul, one_mul, zero_add] at st st'
    have M := Rime.More.through _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A g (planted_reads a) st (planted_ne r) n
    refine ⟨?_, fun b => ?_, M.1, M.2 ⟨width G, by have := width_two G; simp only [max_self]; omega⟩⟩
    · have P := tl.passes _ _ _ _ _ _ _ _ (planted T C' ld r) mark Dealt.Call.isOra _
        (tl.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (planted_reads a)).1
      simpa only [one_mul] using P.2.1 A _ ((tl.owns _ _ _ _ _ _ _ _ _ _ _ A N n).1 _ _ st')
    · exact (Bound.pass tl (planted_ne r) (planted_reads a) st st' b n).1
theorem host : Host := fun _ _ _ _ _ _ => ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
end Rime.Mldsa87.Wide
