import Graupel.Keygen.Links.Proof.Own.EffectCode
/-! # What one move does to the runs and to the table when a test passes only on a tag that was made -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Probed
open Common Common.Channels Moulin.Engine Classical Finset Function
open Suite (lookup)
open Graupel.Keygen.Links (Broad)
open Graupel.Keygen.Links.Cut (session)
open Apart (leaves_map leaves_mono leaves_bind leaves_all link_same)
open Graupel.Keygen.Links.Effects (sight sight_eq)
variable {G : Setup} {J : Joint G} {F : Face G} {ρ : Rules G} (L : Limits) {s : Crs G} {S : Run G → Prop}

theorem forall₂_idxOf {ι β : Type} [BEq ι] [LawfulBEq ι] {R : ι → β → Prop} {l u} (h : List.Forall₂ R l u) {j} (m : j ∈ l) :
    ∃ t, R j t ∧ u[l.idxOf j]? = some t := by
  induction h with
  | nil => cases m
  | @cons a b l u r _ ih =>
    by_cases e : a = j
    · exact ⟨b, e ▸ r, by simp [e]⟩
    · simpa [List.idxOf_cons_ne _ e] using ih ((List.mem_cons.1 m).resolve_left (Ne.symm e))
theorem filled_bare {i : Party G} {d : Digest G} (h : Bare d.1) (ns r) : bare (filled J.engine i d ns r) = filled J.engine i d ns r := by
  obtain ⟨⟨_ | _ | _⟩, l⟩ := d <;> obtain ⟨a, b⟩ := h <;> cases a
  unfold filled
  rw [if_pos (b ▸ mem_univ i)]; rfl
theorem Shows.last {i : Party G} {d : Digest G} {o u} {v : Store J} (h : Shows i d o u v) (two : 2 ≤ G.n) (b : Bare d.1) (four : o ≠ some .four) :
    (u.listed = [] ∧ u.tags ≠ [] ↔ o = some .final) ∧ (o = some .final → ∀ j ≠ i, j ∉ G.C → ∃ t,
      tagAt v i (.final, i, j, between i j d, []) = some t ∧ u.tags[((univ.erase i).sort (· ≤ ·)).idxOf j]? = some t) := by
  rcases o with _ | e
  · exact ⟨iff_of_false (fun c => c.2 (h.1 rfl)) nofun, nofun⟩
  obtain ⟨x, y⟩ := h.2 e rfl
  rw [b.2, union_eq_left.2 (subset_univ _)] at y
  by_cases c : e = .final
  · subst c
    rw [x.2 (by simp)] at y ⊢
    refine ⟨iff_of_true ⟨rfl, fun n => ?_⟩ rfl, fun _ j n c => (forall₂_idxOf y (by simpa using n)).imp fun _ q => ⟨q.1 c, q.2⟩⟩
    have := y.length_eq
    rw [n, length_sort, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, List.length_nil] at this
    omega
  · refine ⟨iff_of_false (fun q => x.1 q.1 ⟨c, ?_⟩) (by simpa using c), fun q => absurd (Option.some.inj q) c⟩
    have m : i ∈ d.1.old := b.2 ▸ mem_univ i
    cases e <;> first | exact m | exact absurd rfl four
variable (hS : Sounds ρ S) (two : 2 ≤ G.n)
include hS two
theorem wire_effect (x : Move F J.engine) (hx : Still (.inl x)) (D : Desk G) (z : Held J.engine × Store J) (ok : ∀ a ∈ z.1.1.runs, S a) :
    Leaves (fun r => Effect S x (sight (D, z.1)) z.2 r.1.1 (sight (r.1.2, r.2.1)) r.2.2) ((wire L s.W x D).serve (code ρ s) z) := by
  cases x with
  | base x => cases hx
  | pass => cases hx
  | G x =>
    rw [wire, serve_map]
    exact leaves_map (leaves_mono ((does_toss along_eq (.G x)).run z) fun r q => ⟨q.2.2.1, sight_eq rfl q.2.1 (by rw [q.1])⟩)
  | key n i j k => rw [wire, serve_map, serve_prim _ rfl]; exact ⟨rfl, rfl⟩
  | start j t =>
    rw [wire, look_seq]
    rcases D.matrices L s.W t with _ | W
    · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    dsimp only
    split_ifs
    swap; · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    rw [serve_seq]
    refine leaves_bind (leaves_op (hS.start F s j t W _)) ?_
    rintro ⟨_ | m, z'⟩ ⟨⟨e, h⟩ | ⟨e, a, h, q⟩, k, v⟩ <;> cases e
    exacts [⟨v, .inl ⟨rfl, sight_eq rfl (by rw [show z'.1.2 = _ from k]) h⟩⟩,
      ⟨v, .inr ⟨rfl, a, sight_eq rfl (by rw [show z'.1.2 = _ from k]) h, q⟩⟩]
  | begin c ns =>
    rw [wire, look_seq, List.getElem?_map]
    rcases ha : z.1.1.runs[c]? with _ | a
    · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    dsimp only [Option.map_some]
    split_ifs with h
    swap; · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    rw [serve_seq]
    refine leaves_bind ((Does.map (W := fun _ _ => True) ((Does.mapM along_eq (W := fun _ _ _ => True) (fun _ _ _ _ _ _ => trivial) _ fun e _ =>
      .ite (fun _ => .map (does_toss along_eq (.commit ((a.dg.1, ns), e) a.party))) fun _ => .pure along_eq fun _ => trivial).mono
        (fun _ _ => id) fun _ _ _ => trivial)).run z) fun r q => ?_
    exact ⟨q.2.2.1, .inr ⟨rfl, h.1, ⟨a, ha, h.2.1⟩, by simp only [sight, q.1, q.2.1]⟩⟩
  | reply c r held sum tags =>
    rw [wire, look_seq, List.getElem?_map]
    rcases ha : z.1.1.runs[c]? with _ | a
    · exact .inl ⟨rfl, rfl, .refl _⟩
    rcases hn : D.nonces c with _ | ns
    · exact .inl ⟨rfl, rfl, .refl _⟩
    dsimp only [Option.map_some]
    refine iteInduction (motive := fun p => Leaves _ (Prog.serve _ p z)) (fun _ => ?_) fun _ => .inl ⟨rfl, rfl, .refl _⟩
    rw [serve_seq]
    refine leaves_bind ((does_hear (P := fun _ => False) ..).run z) ?_
    rintro ⟨_ | ⟨v, y⟩, z₁⟩ ⟨q₁, q₂, q₃, q₄⟩
    · exact .inl ⟨rfl, sight_eq rfl q₂ (by rw [show z₁.1.1 = _ from q₁]), q₃⟩
    dsimp only at q₁ q₂ q₃ q₄ ⊢
    generalize hD : @ite (Desk G) _ (_) _ D = D'
    have n : D'.nonces = D.nonces := by subst hD; split_ifs; exacts [by cases a.dg.1.to <;> rfl, rfl]
    rw [serve_seq]
    rcases hw : a.wait with _ | ⟨e, f⟩
    · rw [serve_op, q₁, Apart.step_idle fun _ x => by cases ha.symm.trans x; exact hw]
      exact .inl ⟨rfl, sight_eq n q₂ rfl, q₃⟩
    have sa := ok a (List.mem_of_getElem? ha)
    have found (l : a.dg.2.length = 1) : Found a.party .one a.dg z₁.2 := q₄ rfl _ (by rw [hw]; exact hS.one sa hw l)
    refine leaves_bind (leaves_op (hS.step F s c (filled J.engine a.party a.dg ns r) held v.1 y _ (q₁ ▸ ha) (by simp [hw]) sa
      fun b => filled_bare b ..)) ?_
    rw [q₁]
    rintro ⟨_ | m, z₂⟩ ⟨⟨b, h₁, h₂, h₃, h₄, h₅, h₆⟩, k, k'⟩
    · exact .inr ⟨a, ha, ns, hn, by simp [hw], b, sight_eq n (by rw [show z₂.1.2 = _ from k, q₂]) h₁, h₂, h₃, h₄, fun _ => h₅ rfl,
        (show z₂.2 = _ from k') ▸ q₃.mono nofun, (show z₂.2 = _ from k') ▸ found, nofun⟩
    obtain ⟨fin, four⟩ := h₆ m rfl
    dsimp only at k k' ⊢
    rw [serve_seq]
    refine leaves_bind ((does_emit m).run z₂) fun u ⟨p₁, p₂, p₃, p₄⟩ => .inr ⟨a, ha, ns, hn, by simp [hw], b,
      sight_eq n (by rw [p₂, k, q₂]) (by rw [p₁]; exact h₁), h₂, h₃, h₄, nofun, (q₃.mono nofun).trans ((k' ▸ p₃).mono ?made),
      fun l => (found l).grow (k' ▸ p₃).1, ?shown⟩
    case made =>
      rintro ⟨_, _⟩ ⟨o, x, q, w⟩ rfl
      exact ⟨fin.1 o, by rw [h₃, ← w rfl]; exact q⟩
    case shown =>
      rintro _ ⟨⟩ t
      rw [← fin, h₃]
      exact p₄.last two t (four t)
variable (Φ : Wider J.engine)
omit hS two in
theorem lines_flat (x) (w : Whole J.engine) (v : Store J) : (linesP (F := F) Φ ρ L s x w).serve still v = (fun r => ((r.1.1, r.1.2, r.2.1), r.2.2)) <$>
    (Named.padding Φ x w.1).serve (fun y (u : (Desk G × Held J.engine) × Store J) =>
      (fun r => (r.1.1, r.1.2, r.2)) <$> (carriedP ρ L s y u.1).serve still u.2) (w.2, v) := by
  rw [linesP, serve_map, serve_serve_pair, Functor.map_map]
theorem lines_effect (x : Move F J.engine) (hx : Still (.inl x)) (w : Whole J.engine) (v : Store J) (ok : ∀ a ∈ w.2.2.1.runs, S a) :
    Leaves (fun r => Effect S x (sight w.2) v r.1.1 (sight r.1.2.2) r.2) ((linesP Φ ρ L s (.inl x) w).serve still v) := by
  rw [lines_flat]
  generalize hh : (fun y (u : (Desk G × Held J.engine) × Store J) =>
    (fun r => (r.1.1, r.1.2, r.2)) <$> (carriedP (F := F) ρ L s y u.1).serve still u.2) = h
  have p (x : Move F J.engine) (hx : Still (.inl x)) (v) :
      Leaves (fun r => Effect S x (sight w.2) v r.1 (sight r.2.1) r.2.2) ((Named.pass x).serve h (w.2, v)) := by
    have : (fun (x : Op F ⊕ Prim J.engine) (u : Held J.engine × Store J) => (fun r => (r.1.1, r.1.2, r.2)) <$>
        ((Prog.ask (Sum.inl x) .ret : Prog _ (Asked F J.engine) _).serve (groundP ρ s) u.1).serve still u.2) = code ρ s :=
      funext₂ fun _ _ => congrArg (_ <$> Prog.serve still · _) (serve_call ..)
    subst hh
    refine Eq.mpr (congrArg _ (serve_call ..)) (leaves_map ?_)
    rw [carriedP, serve_map, wiring, serve_via, serve_serve_pair, this]
    exact leaves_map (leaves_map (wire_effect L hS two x hx w.2.1 (w.2.2, v) ok))
  have share (k i d) : Leaves (fun r => r.2.1 = w.2 ∧ Adds (fun _ => False) v r.2.2) ((Named.zeroShare Φ k i d).serve h (w.2, v)) := by
    rw [Named.zeroShare, serve_map]
    refine leaves_map ?_
    clear p
    induction (d.1.old.erase i).sort (· ≤ ·) generalizing v with
    | nil => exact ⟨rfl, .refl _⟩
    | cons j l ih =>
      rw [List.mapM_cons, serve_seq]
      refine leaves_bind (P := fun r => r.2.1 = w.2 ∧ Adds (fun _ => False) v r.2.2) ?_ ?_
      · rw [serve_map]
        refine leaves_map ?_
        dsimp only
        split_ifs
        · exact ⟨rfl, .refl _⟩
        subst hh
        refine Eq.mpr (congrArg _ (serve_call ..)) (leaves_map ?_)
        exact leaves_bind (leaves_map (leaves_mono (leaves_look (P := fun _ => False) _ v nofun) fun _ q => q.1)) fun _ q => ⟨rfl, q⟩
      rintro ⟨y, _, v'⟩ ⟨rfl, a⟩
      rw [serve_seq]
      exact leaves_bind (ih v') fun _ q => ⟨q.1, a.trans q.2⟩
  refine leaves_map ?_
  cases x with
  | reply c r held sum tags =>
    rw [Named.padding]
    split
    split_ifs
    · rw [serve_seq]
      refine leaves_bind (share ..) ?_
      rintro ⟨y, _, v'⟩ ⟨rfl, a⟩
      rw [serve_map]
      refine leaves_map (leaves_mono (p (.reply c r (cells y) sum tags) trivial v') ?_)
      rintro _ (⟨q₁, q₂, q₃⟩ | ⟨b, q₁, ns, q₂, q₃, b', q₄, q₅, q₆, q₇, q₈, q₉, q⟩)
      exacts [.inl ⟨q₁, q₂, a.trans q₃⟩, .inr ⟨b, q₁, ns, q₂, q₃, b', q₄, q₅, q₆, q₇, q₈, (a.mono nofun).trans q₉, q⟩]
    all_goals rw [serve_map]; exact leaves_map (p _ hx v)
  | _ => rw [Named.padding, serve_map]; exact leaves_map (p _ hx v)
omit hS two in
theorem lines_small (y : Small J.engine) (w : Whole J.engine) (v : Store J) :
    Leaves (fun r => r.2 = v ∧ sight r.1.2.2 = sight w.2) ((linesP (F := F) Φ ρ L s (.inr y) w).serve still v) := fun _ => ⟨rfl, rfl⟩
end MoulinUnaided.EngineWire.Probed
