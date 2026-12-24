import Moulin.Proof.Majority.Roster.HalfLoose
open Common.Hop MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.CheckLayer
noncomputable section
namespace Moulin.Proof.Half
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.LatticeCommit (ComKeys Value Bits sigma fit)
open MoulinUnaided.Whole.CheckLayer (Reading Reply Low Log net look ran held retag Inner takes real loose Pay Pend Kept fill fill_congr fill_set fill_erase)
open MoulinUnaided.Whole.CheckKeys (Rings Keyless Plain Seats Seated layer layer_cases takes_cases still_fill worth worth_ret worth_draw worth_keyless worth_none worth_gate sets_gate)
open Common.Hop (val)
open Common.Hop (eval)
open Shared.Gauss.Tool.Hyb (avg_comm avg_const avg_map avg_bind')
open scoped ENNReal
variable {G : Setup} {α γ τ υ Q ι : Type} {R : Q → Type} {g : (x : Q) → υ → PMF (R x × υ)} {h : MoulinUnaided.Whole.CheckLayer.Inner G τ R} {O : Table}
  {K : ℕ → ComKeys (eng G)} {β : ℕ → Reading G} {S₀ : List (Finset (Party G))} {ok : (x : Q) → R x → Prop}
  (hh : h.Fits) (hs : Seats h) (ht : Tracks O h ok) (hg : ∀ x t, ∀ r ∈ (g x t).support, ok x r.1)

include ht in
theorem due_held {n : Notes G} {w r j} (a : Shadows n (h.get w)) (p : Pend (h.get w) r j) (c : ¬ n.Leads r j) :
    h.due w r j = .pure (held (n.stage r j)) := by
  rw [Inner.due, ht.quiet w r j ((other_iff a.seated r j).2 c), ← a.stage r j c (.inr p.2), held_plain]
  exact (PMF.pure_map _ _).trans (congrArg PMF.pure (add_zero _))
include hh hs ht in
theorem third_shadows {n : Notes G} {w r j l μ} {φ : Moulin.F → τ} (a : Shadows n (h.get w))
    (e : Draws μ (fun σ => ((some (.opening σ), none), φ σ)) (h.answer (net r j (.coms l)) w))
    (hφ : ∀ σ σ', h.put (φ σ) (retag (h.get (φ σ)) σ') = φ σ') (σ) :
    Shadows (Hop.eval O (n.follow (net r j (.coms l)) (some .quiet, none))) (h.get (φ σ)) := by
  have y := ((lands_of (hs (net r j (.coms l)) w _ a.seated)).both (ht.went (net r j (.coms l)) w)).mono fun _ e => a.went e.2 e.1
  obtain ⟨σ', y⟩ : ∃ σ', Shadows (Hop.eval O (n.follow (net r j (.coms l)) (some .quiet, none))) (h.get (φ σ')) := by
    rcases e with ⟨σ', -, e⟩ | ⟨ν, e', -, e⟩ <;> rw [e] at y
    · exact ⟨σ', y⟩
    · obtain ⟨b, m⟩ := ν.support_nonempty
      exact ⟨e' b, y b m⟩
  rw [← hφ σ' σ, hh.get]
  exact ⟨y.seated, y.stage, y.rid⟩
include hh hs ht hg
theorem layer_eq (x : Ask G) (hx : Keyless x) (log : Log G) {F : Pay G τ υ (Reply x × Log G)} {F'} (hF : Fills h K S₀ F F') :
    Fills h K S₀ (fun (_ : Unit) z t => MoulinUnaided.Whole.CheckLayer.mean g (making h K loose) F (MoulinUnaided.Whole.CheckKeys.layer β K x log) z t)
      fun _ z t => MoulinUnaided.Whole.CheckLayer.mean g (lating h O K) F' (MoulinUnaided.Whole.CheckKeys.layer β K x log) z t := by
  rcases layer_cases K β x hx log with hp | ⟨r, j, y, rfl, hj, e⟩
  · exact plain_eq hh hs ht hg hF hp
  simp only [e, MoulinUnaided.Whole.CheckLayer.mean_bind]
  refine plain_eq (g := g) (p := call (Low.pass look)) hh hs ht hg (fun v => plain_eq (g := g) (p := call (Low.seats r)) hh hs ht hg
    (fun P₀ n w t P κ i eq => ?_) ⟨trivial, fun _ => trivial⟩ ()) ⟨⟨trivial, trivial⟩, fun _ => trivial⟩
  rcases takes_cases (K r) (β r) r j y (v.1.1 r j) P₀ log with hp | ⟨hy, e⟩ | ⟨l, f, f', e, hp, hf⟩
  · exact plain_eq hh hs ht hg hF hp () n w t P κ i eq
  · subst eq
    simp only [e, MoulinUnaided.Whole.CheckLayer.mean_bind]
    refine pass_eq hs ht hg (x := net r j y) _ (hh.second r j y w hy) i.2.1 fun o t e a => ?_
    obtain ⟨sets, made⟩ := follow_sets (O := O) n (net r j y) o.1
    rw [show ran (net r j y) o.1 n.sets = n.sets from rfl]
    split_ifs at e ⊢
    swap
    · simp only [MoulinUnaided.Whole.CheckLayer.mean_pure]
      rw [(i.calm e a).2]
      exact hF _ _ _ t P κ (i.calm (K := K) e a).1 sets
    generalize Hop.eval O (n.follow (net r j y) o.1) = n' at sets made a ⊢
    have hn : (r, j) ∉ P := fun m => e.1 ((i.2.2 _).1.1 m).1
    have kept (u) : MoulinUnaided.Whole.CheckLayer.fill (owes h K w n) P κ = MoulinUnaided.Whole.CheckLayer.fill (owes h K o.2 (n'.keep r j u)) P κ := still_fill e.2.2.2 (fun p hp =>
      ⟨fun e' => hn (e' ▸ hp), ((i.2.2 p).1.1 hp).1, by rw [← made]; exact congrArg _ (set_other _ u fun e' => hn (e' ▸ hp))⟩) κ
    have at' (u P' κ') (p) (b : ¬ p = (r, j)) (e' : κ' p.1 p.2 = κ p.1 p.2) (l : p ∈ P' ↔ p ∈ P) : At h (n'.keep r j u) o.2 P' κ' p :=
      i.at (n' := n'.keep r j u) e.2.2.2 (x := net r j y) (m := o.1) sets b (by rw [← made]; exact set_other _ u b) e' l
    have c' : (lead (n.sets.getD r ∅) = some j) = n'.Leads r j := by rw [Notes.Leads, sets]; rfl
    simp only [MoulinUnaided.Whole.CheckLayer.mean_map, mk_commit, lt_commit, c']
    by_cases c : n'.Leads r j
    · simp only [if_pos c, loose, avg_bind', Shared.Gauss.Tool.Hyb.avg_map]
      rw [avg_comm]
      simp only [avg_comm (MoulinUnaided.Whole.CheckLayer.fill ..)]
      rw [avg_comm]
      refine congrArg _ (funext fun u => ?_)
      rw [← hF _ (n'.keep r j (u, 0)) o.2 t ((r, j) :: P) κ ⟨List.nodup_cons.2 ⟨hn, i.1⟩, ⟨a.seated, a.stage, a.rid⟩, fun p => ?_⟩ sets,
        MoulinUnaided.Whole.CheckLayer.fill, avg_bind']
      · simp only [owes, MoulinUnaided.Whole.CheckKeys.owes, avg_bind', Shared.Gauss.Tool.Hyb.avg_map, fill_set hn, update_self]
        rw [kept (u, 0)]
        rfl
      · by_cases b : p = (r, j)
        · subst b; exact ⟨iff_of_true List.mem_cons_self ⟨e.2.1, c⟩, fun _ z => (z c).elim⟩
        · exact at' _ _ _ p b rfl (by rw [List.mem_cons, or_iff_right b])
    · have d := due_held ht a e.2.1 c
      simp only [if_neg c, d, avg_pure]
      rw [avg_comm]
      refine congrArg _ (funext fun u => ?_)
      rw [← hF _ (n'.keep r j u) o.2 t P (κ.set (r, j) (held (n'.stage r j), u.2)) ⟨i.1, ⟨a.seated, a.stage, a.rid⟩, fun p => ?_⟩ sets,
        fill_set hn, Shared.Gauss.Tool.Hyb.avg_map, kept u]
      · rfl
      · by_cases b : p = (r, j)
        · subst b
          exact ⟨iff_of_false hn fun z => c z.2, fun _ _ => by rw [Kept.set_self]; exact ⟨d, by simp only [update_self]⟩⟩
        · exact at' _ _ _ p b (set_other _ _ b) .rfl
  · subst eq
    simp only [e, MoulinUnaided.Whole.CheckLayer.mean_bind]
    rcases hh.third r j l w with e | ⟨hp, φ, e, hφ, hs'⟩
    · refine pass_eq hs ht hg (x := net r j (.coms l)) _ (T := (· = ((none, none), w))) (by rw [e]; rfl) i.2.1 ?_
      rintro _ t rfl -
      exact plain_eq hh hs ht hg hF hp () n w t P κ i rfl
    have a := third_shadows hh hs ht i.2.1 e hφ
    obtain ⟨sets, made⟩ := follow_sets (O := O) n (net r j (.coms l)) (some .quiet, none)
    refine (congrArg _ (funext fun κ => mk_pass _ _ w t (net r j (.coms l)) _ κ)).trans
      (Eq.trans ?_ (lt_pass n w t (net r j (.coms l)) _).symm)
    simp only [e.val, hf, MoulinUnaided.Whole.CheckLayer.mean_map, mk_opening, lt_opening, hφ, Shared.Gauss.Tool.Hyb.avg_const, ran,
      show ∀ σ, n.follow (net r j (.coms l)) (some (.opening σ), none) = n.follow (net r j (.coms l)) (some .quiet, none) from fun _ => rfl]
    generalize Hop.eval O (n.follow (net r j (.coms l)) (some .quiet, none)) = n' at sets made a ⊢
    have c' : n'.Leads r j = n.Leads r j := by rw [Notes.Leads, sets]; rfl
    have kept (σ P' κ') (b : ∀ p ∈ P', p ≠ (r, j) ∧ p ∈ P) : MoulinUnaided.Whole.CheckLayer.fill (owes h K w n) P' κ' = MoulinUnaided.Whole.CheckLayer.fill (owes h K (φ σ) n') P' κ' :=
      still_fill (hs' σ).2 (fun p hp => ⟨(b p hp).1, ((i.2.2 p).1.1 (b p hp).2).1, by rw [made]⟩) κ'
    have holds (σ P' κ') (d : P'.Nodup) (z : (r, j) ∉ P') (b : ∀ p, ¬ p = (r, j) → κ' p.1 p.2 = κ p.1 p.2 ∧ (p ∈ P' ↔ p ∈ P)) :
        Holds h n' (φ σ) P' κ' := ⟨d, a σ, fun p => if c : p = (r, j) then
      by subst c; exact ⟨iff_of_false z fun y => (hs' σ).1 y.1, fun y => ((hs' σ).1 y).elim⟩
      else i.at (hs' σ).2 (x := net r j (.coms l)) (m := (some .quiet, none)) sets c (by rw [made]) (b p c).1 (b p c).2⟩
    simp only [c', made]
    by_cases c : n.Leads r j
    · have hn : (r, j) ∉ P.erase (r, j) := i.1.not_mem_erase
      rw [fill_erase i.1 ((i.2.2 (r, j)).1.2 ⟨hp, c⟩), owes, MoulinUnaided.Whole.CheckKeys.owes, avg_bind', avg_bind']
      refine congrArg _ (funext fun ν => ?_)
      rw [Shared.Gauss.Tool.Hyb.avg_map, if_pos c]
      refine congrArg _ (funext fun b => ?_)
      rw [← hF _ n' _ t (P.erase (r, j)) (κ.set (r, j) (_, b)) (holds ν _ _ (i.1.erase _) hn fun p e' =>
          ⟨set_other _ _ e', List.mem_erase_of_ne e'⟩) sets,
        ← kept ν _ _ fun p hp => ⟨fun e' => hn (by cases e'; exact hp), List.mem_of_mem_erase hp⟩, fill_set hn, Shared.Gauss.Tool.Hyb.avg_map, Shared.Gauss.Tool.Hyb.avg_map]
      exact congrArg _ (funext fun κ => by rw [Kept.set_self κ (r, j)])
    · have hn : (r, j) ∉ P := fun m => c ((i.2.2 _).1.1 m).2
      obtain ⟨d, b⟩ := (i.2.2 (r, j)).2 hp c
      rw [fill_at hn κ fun o κ' => F (f' o) ((n.sets, κ'), φ o.1) t, d, avg_pure, if_neg c, avg_pure, ← b,
        ← hF _ n' _ t P κ (holds _ _ _ i.1 hn fun _ _ => ⟨rfl, .rfl⟩) sets, ← kept _ _ _ fun p hp => ⟨fun e' => hn (e' ▸ hp), hp⟩]
theorem loose_eq {key : ι → ComKeys (eng G)} {β : Rings G ι → ℕ → Reading G} (fin : α → τ → υ → ℝ≥0∞) (B) (l : Rings G ι)
    (log : Log G) : Fills h (l.keys key) (l.map (·.1))
      (fun (_ : Unit) z t => worth g (making h · loose) β key (fun a z => fin a z.2) B l log z t)
      fun _ z t => worth g (lating h O) β key (fun a z => fin a z.2) B l log z t := by
  induction B generalizing l log with
  | ret a => exact fun _ n w t P κ _ _ => by simp only [worth_ret, Shared.Gauss.Tool.Hyb.avg_const]
  | draw q k ih =>
    intro _ n w t P κ i e
    simp only [worth_draw]
    rw [avg_comm]; exact congrArg _ (funext fun b => ih b l log () n w t P κ i e)
  | ask x k ih =>
    intro _ n w t P κ i e
    obtain ⟨x, o⟩ := x
    by_cases hx : Keyless x
    · simp only [worth_keyless _ _ _ _ _ _ _ _ _ hx]
      exact layer_eq hh hs ht hg x hx log (fun r => ih r.1 l r.2 ()) () n w t P κ i e
    rcases x with _ | _ | ⟨rid, a, u, out⟩
    iterate 2 exact (hx trivial).elim
    rcases o with _ | m
    · simp only [worth_none]; exact ih _ l log () n w t P κ i e
    · simp only [worth_gate]
      rw [← e]
      refine pass_eq hs ht hg _ (hh.calm (.gate rid a u out) w trivial) i.2.1 fun o t s b => ?_
      have sets := sets_gate l rid a u out m o.1
      rw [(i.calm s b).2, e, ← sets]
      refine Eq.trans (congrArg (avg · _) (fill_congr (fun p hp => ?_) κ))
        (ih (o.1, []) _ log () _ o.2 t P κ (i.calm (K := l.keys key) s b).1 ((follow_sets ..).1.trans (e ▸ sets.symm)))
      have lt : p.1 < l.length := by
        have := congrArg List.length (i.2.1.seated.1.trans e)
        rw [List.length_map, List.length_map] at this
        exact this ▸ ((i.2.2 p).1.1 hp).1.1
      unfold owes MoulinUnaided.Whole.CheckKeys.owes Rings.keys
      split_ifs
      exacts [by rw [List.getElem?_append_left lt], rfl]
end Moulin.Proof.Half
