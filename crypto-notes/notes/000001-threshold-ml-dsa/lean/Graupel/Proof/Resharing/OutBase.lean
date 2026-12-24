import Graupel.Proof.Top.OutBase
import Graupel.Statement.Resharing.Reductions
open Common.Hop Graupel.Proof.Text
/-! # Graupel across resharing: the players over a box of key stores, as one program -/
noncomputable section
namespace Graupel.Reshare.Out
open Classical Function Common Common.Threshold
open Common (Tab avg avg_pure lazy_map laws right)
open Common.Hop (play val raise)
open Common (Nothing Layer Game)
open Common (via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_via serve_kept serve_then serve_map map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed leaves_then leaves_via)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {CT Q Z Z' α β γ τ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

instance : ∀ z : Oracles, Countable z.Ans := by rintro (_ | _) <;> infer_instance

/-! ## Names of committees and requests -/
section
variable (F : Prims E L kem.CT) (l : Trace E L)
/-- Each name is the hash of a listed input for its committee. -/
def Titled (names : L.Place → Digest) : Prop := ∀ r : L.Place, ∃ k,
  .inl (.committee (L.t r) (L.n r) r k) ∈ l.runs ∧ names r = F.hash (.inr (.committee (L.t r) (L.n r) r k))
/-- The digest d names the listed request q. -/
def Names (q : Request L) (d : Digest) : Prop :=
  ∃ names, Titled F l names ∧ .inl (q.task names) ∈ l.runs ∧ d = F.hash (.inr (q.task names))
variable {F l} {l' : Trace E L}
theorem Titled.mono {names} (h : Titled F l names) (sub : l.runs ⊆ l'.runs) : Titled F l' names :=
  fun r => let ⟨k, a, b⟩ := h r; ⟨k, sub a, b⟩
theorem Names.mono {q d} (h : Names F l q d) (sub : l.runs ⊆ l'.runs) : Names F l' q d :=
  let ⟨n, a, b, c⟩ := h; ⟨n, a.mono sub, sub b, c⟩
theorem Names.inj (apart : Apart F l) {q q' d} (h : Names F l q d) (h' : Names F l q' d) : q = q' := by
  have mem {x} (h : Sum.inl x ∈ l.runs) : Sum.inr x ∈ l.hashed :=
    List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_filterMap.2 ⟨_, h, rfl⟩, rfl⟩)
  obtain ⟨n, a, b, c⟩ := h; obtain ⟨n', a', b', c'⟩ := h'
  have place {r r'} (e : n r = n' r') : r = r' := by
    obtain ⟨_, x, y⟩ := a r; obtain ⟨_, x', y'⟩ := a' r'
    exact Fin.ext (RunInput.committee.inj (Sum.inr.inj (apart _ (mem x) _ (mem x') (y.symm.trans (e.trans y'))))).2.2.1
  obtain ⟨e₁, e₂, e₃, e₄⟩ := RunInput.task.inj (Sum.inr.inj (apart _ (mem b) _ (mem b') (c.symm.trans c')))
  cases q; cases q'; cases e₁; cases e₄; cases place e₂; cases place e₃; rfl
theorem titled_first (ek table x s) : Titled F (.first ek table) (cores F ek table x s).names :=
  fun r => ⟨_, List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩, rfl⟩
theorem mem_first {ek table e} (m : e ∈ (Trace.first (E := E) (L := L) (kem := kem) ek table).runs) : ∃ r, e = .inl (roster ek r) :=
  let ⟨r, _, x⟩ := List.mem_map.1 m; ⟨r, x.symm⟩
end

/-! ## The flat game -/
abbrev Box (L : Line) (CT : Type) (V : Z → Type) (τ : Type) := (x : StoreCall L CT) → τ → Prog Z V (x.Ans × τ)
/-- The trace after the hash of x. -/
def hashed (l : Trace E L) : Hashed E L → Trace E L
  | .inl x => { l with base := x :: l.base } | .inr x => { l with runs := .inl x :: l.runs }
/-- The trace after the call x of the key store, with the answer y. -/
def drawn (l : Trace E L) : (x : KeyCall L CT) → x.Ans → Trace E L
  | .draw _ _ .nonce _, u => { l with runs := .inr u :: l.runs } | _, _ => l
variable (F : Prims E L kem.CT) (C : Finset (Seat L))
  (ora : (z : Oracles) → Prog Z V z.Ans) (box : Box L kem.CT V τ) (first : Prog Z V (Issued L kem × τ))
/-- The calls of the code of machine s, on the trace and the box. -/
def served (s : Seat L) : (x : Ask E L kem.CT) → Trace E L × τ → Prog Z V (x.Ans × Trace E L × τ)
  | .oracle z, u => (·, u) <$> ora z
  | .hash x, u => pure (F.hash x, hashed u.1 x, u.2)
  | .key x, u => (fun y => (y.1, drawn u.1 x y.1, y.2)) <$> box (s, x) u.2
def begun (k : Issued L kem) (d : Table × (Party → RQ)) : Given F × Players F :=
  (((d.1, k.1), fun s => (k.2 s).map (cores F k.1 d.1 d.2 s, ·, k.1)),
    ⟨⟨(d.1, k.1), C.toList.map .corrupt⟩, cores F k.1 d.1 d.2, .first k.1 d.1⟩)
def opening : Prog Z V (Given F × Players F × τ) :=
  first >>= fun k => (fun d => ((begun F C k.1 d).1, (begun F C k.1 d).2, k.2)) <$> (dealt L).via fun z => ora (.inl z)
abbrev Moved (E : Evaluator) (L : Line) (CT : Type) := (Output ⊕ Reply CT) × Core E L
/-- The players after the step x of machine i in the run r, which ended with y and the trace l. -/
def after (g : Players F) (i : Seat L) (r : ℕ) (x : Command (types L kem.EK) ⊕ (scheme F).In) (y : Moved E L kem.CT)
    (l : Trace E L) : Players F := ⟨g.log.add (.step i r x y.1 (notes g.log.pub.1.pk y.1)), update g.core i y.2, l⟩
def stepping (w : Players F × τ) (i : Seat L) (r : ℕ) (x : Command (types L kem.EK) ⊕ (scheme F).In) :
    Prog Z V (Moved E L kem.CT × Trace E L × τ) := ((w.1.core i).step r x).serve (served F ora box i) (w.1.trace, w.2)
def hosting : (x : Move (scheme F)) → Players F × τ → Prog Z V (x.Reply × Players F × τ)
  | .oracle z, w => (·, w) <$> ora z
  | .step i r x, w => if Allowed F w.1.log i r x then
      (fun y => (some (y.1.1, notes w.1.log.pub.1.pk y.1.1), after F w.1 i r x y.1 y.2.1, y.2.2)) <$> stepping F ora box w i r x
    else pure (none, w)
  | .corrupt _, w => pure (none, w)
  | .ideal _ x, _ => x.elim
/-- The run up to the last step. -/
def stage (A : Adversary F) : Prog Z V (Forgery (types L kem.EK) × Players F × τ) :=
  opening F C ora first >>= fun y => (A y.1).serve (hosting F ora box) y.2

/-! ## Routes -/
section
variable (r : (z : Z) → Prog Z' V' (V z))
theorem served_via (s x u) : (served F ora box s x u).via r =
    served F (fun z => (ora z).via r) (fun x t => (box x t).via r) s x u := by
  cases x <;> simp only [served, Hop.via_map, Hop.via_pure]
theorem opening_via : (opening F C ora first).via r = opening F C (fun z => (ora z).via r) (first.via r) := by
  simp only [opening, Hop.via_bind, Hop.via_map, via_twice]
theorem hosting_via (x w) : (hosting F ora box x w).via r =
    hosting F (fun z => (ora z).via r) (fun x t => (box x t).via r) x w := by
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact Hop.via_map ..
  · simp only [hosting, via_ite, Hop.via_map, Hop.via_pure, stepping, Hop.via_serve, served_via]
  · rfl
  · exact x.elim
theorem stage_via (A) : (stage F C ora box first A).via r =
    stage F C (fun z => (ora z).via r) (fun x t => (box x t).via r) (first.via r) A := by
  simp only [stage, Hop.via_bind, opening_via, Hop.via_serve, hosting_via]
end

/-! ## The layers are the flat game -/
/-- The route of a lower layer's calls in a chain of two layers. -/
def beyond {Z₀ : Type} {V₀ : Z₀ → Type} : (y : Q ⊕ Z) → Prog (Q ⊕ Z₀ ⊕ Z) (Two R (Two V₀ V)) (Two R V y)
  | .inl g => call (Sum.inl g) | .inr z => call (Sum.inr (Sum.inr z))
theorem right_eq {Z₀ : Type} {V₀ : Z₀ → Type} (p : Prog (Q ⊕ Z) (Two R V) α) : right (V₀ := V₀) p = p.via beyond := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask y k ih => cases y <;> exact congrArg _ (funext ih)
section
variable (fin : Forgery (types L kem.EK) → Players F → Prog Oracles Oracles.Ans α)
  (B : Layer (Issued L kem) (StoreCall.Ans (L := L) (CT := kem.CT)) α Unit R β)
def near (z : Oracles) : Prog (Q ⊕ Oracles ⊕ Z) (Two R (Two Oracles.Ans V)) z.Ans := call (Sum.inr (Sum.inl z))
theorem inner_near (p : Prog Oracles Oracles.Ans γ) (s) :
    (p.via fun z => (call (Sum.inr z) : Over L kem.CT _)).serve (B.inner Oracles.Ans) s = (·, s) <$> p.via near := by
  rw [Proof.Text.serve_via]; exact serve_kept (r := near) (fun _ => rfl) p
theorem chain_first : ((players F C fin).comp B).first () = opening F C near (right (B.first ())) := by
  show right _ >>= _ = right _ >>= _
  refine congrArg _ (funext fun k => ?_)
  have := inner_near B ((dealt L).via fun z => call (Sum.inl z)) k.2
  rw [via_twice, via_twice] at this
  simp only [players, Proof.Text.serve_map]
  erw [this, map_twice, map_twice]
theorem chain_last (f w) :
    ((players F C fin).comp B).last f w = (fin f w.1).via near >>= fun a => right (B.last a w.2) := by
  show ((fin f w.1).via _).serve _ w.2 >>= _ = _
  erw [inner_near, map_then]
  rfl
theorem chain_host (x w) :
    ((players F C fin).comp B).host x w = hosting F near (fun x t => right (B.host x t)) x w := by
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · rfl
  · have one (x : Ask E L kem.CT) (u : Trace E L × B.σ) : served F near (fun x t => right (B.host x t)) i x u =
        Law.nest (serving F i) (B.inner Oracles.Ans) x u := by
      have key (x : KeyCall L kem.CT) : (call (Sum.inl (i, x)) : Over L kem.CT _).serve (B.inner Oracles.Ans) u.2 =
          right (B.host (i, x) u.2) := Proof.Text.bind_done _
      rcases x with z | (x | x) | x
      · rfl
      · rfl
      · rfl
      · rcases x with _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ | _ | _ | _ <;>
          (simp only [served, serving, Law.nest, Proof.Text.serve_map, map_twice]; erw [key]; rfl)
    by_cases ok : Allowed F w.1.log i n x
    · refine (congrArg (fun p => _ <$> Prog.serve (B.inner Oracles.Ans) p w.2) (if_pos ok)).trans
        (Eq.trans ?_ (if_pos ok).symm)
      unfold stepping
      rw [funext fun x => funext (one x), Law.serve_serve]
      erw [Proof.Text.serve_map, map_twice, map_twice]
      rfl
    · exact (congrArg (fun p => _ <$> Prog.serve (B.inner Oracles.Ans) p w.2) (if_neg ok)).trans (if_neg ok).symm
  · rfl
  · exact x.elim
end
/-! ## A box with nothing below -/
/-- The oracles and the cells of the box. -/
def cell (z : Oracles) : Prog (Oracles ⊕ Z) (Two Oracles.Ans V) z.Ans := call (Sum.inl z)
/-- Code of the box, beside the oracles. -/
def boxed (p : Prog (Empty ⊕ Z) (Two Nothing V) α) : Prog (Oracles ⊕ Z) (Two Oracles.Ans V) α := raise (right p)
section
variable (fin : Forgery (types L kem.EK) → Players F → Prog Oracles Oracles.Ans α)
  (B : Layer (Issued L kem) (StoreCall.Ans (L := L) (CT := kem.CT)) α Unit Nothing β)
/-- The run of the players over the box B, up to the last step. -/
def staging (A : Adversary F) := stage F C cell (fun x t => boxed (B.host x t)) (boxed (B.first ())) A
def ending (r : Forgery (types L kem.EK) × Players F × B.σ) : Prog (Oracles ⊕ B.Z) (Two Oracles.Ans B.V) β :=
  (fin r.1 r.2.1).via cell >>= fun a => boxed (B.last a r.2.2)
theorem chain_law (A : Adversary F) (g) : fixed g (((players F C fin).comp B).run A ()) =
    lazy (laws Oracles.dist B.ν) (staging F C B A >>= ending F fin B) fun _ => none := by
  refine (fixed_aside ..).trans (congrArg (lazy _ · _) ?_)
  have host : ((players F C fin).comp B).host = _ := funext fun x => funext (chain_host F C fin B x)
  have last : ((players F C fin).comp B).last = _ := funext fun x => funext (chain_last F C fin B x)
  have e : raise (stage F C near (fun x t => right (B.host x t)) (right (B.first ())) A >>= fun r =>
      (fin r.1 r.2.1).via near >>= fun a => right (B.last a r.2.2)) = staging F C B A >>= ending F fin B := by
    simp only [raise, Hop.via_bind, stage_via, via_twice]
    rfl
  rw [chain_first, host, last, ← e, stage, then_assoc]
  rfl
end
theorem chain_chance (fin : Forgery (types L kem.EK) → Players F → Prog Oracles Oracles.Ans α)
    (B : Layer (Issued L kem) (StoreCall.Ans (L := L) (CT := kem.CT)) α Unit Nothing Bool) (A : Adversary F) :
    Game.chance ((players F C fin).comp B) A =
      (lazy (laws Oracles.dist B.ν) (staging F C B A >>= ending F fin B) (fun _ => none) true).toReal := by
  rw [Game.chance, odds, chain_law]
end Graupel.Reshare.Out
