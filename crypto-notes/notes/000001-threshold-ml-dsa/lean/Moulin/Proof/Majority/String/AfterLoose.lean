import Moulin.Proof.Majority.String.AfterBase
open MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.CheckKeys
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.LatticeCommit (ComKeys ComKey Value Bits com sigma fit gap gaps)
open MoulinUnaided.Whole.CheckLayer (Reading up Reply Low Log net look ran held retag Inner Notes takes Quads Made Calm Before real loose Pay mean mean_call mean_pure mean_ret mean_draw mean_ask mean_bind mean_map val_mono val_same val_add val_avg left Pend Kept fill fill_congr fill_set fill_erase Lists)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (val_pure val_bind val_map val_sample avg_comm avg_add avg_const avg_mono avg_map avg_bind')
open scoped ENNReal
variable {G : Setup} {α γ τ υ Q ι : Type} {R : Q → Type} {g : (x : Q) → υ → PMF (R x × υ)} {h : CheckLayer.Inner G τ R}
  {K : ℕ → ComKeys (eng G)} {β : ℕ → Reading G} {S₀ : List (Finset (Party G))}
variable (h K) in
def owes (w : τ) (made : ℕ → Party G → Value) (p : ℕ × Party G) : PMF (Moulin.F × Bits) :=
  (h.due w p.1 p.2).bind fun σ => (fit (K p.1 p.2) (sigma (Moulin.coords σ)) (made p.1 p.2)).map (σ, ·)
variable (h K S₀) in
def Fills (F : Pay G τ υ γ) (F' : γ → Made G × τ → υ → ℝ≥0∞) : Prop := ∀ a S made w t P κ, CheckLayer.Lists h w P → Seated S₀ (h.get w) →
  avg (CheckLayer.fill (owes h K w made) P κ) (fun κ => F a ((S, κ), w) t) = F' a ((S, made), w) t
theorem still_fill {but} {w w' : τ} (s : h.Still but w w') {P : List (ℕ × Party G)} {made made' : ℕ → Party G → Value}
    (hP : ∀ p ∈ P, ¬ but p ∧ Pend (h.get w) p.1 p.2 ∧ made' p.1 p.2 = made p.1 p.2) (κ) :
    CheckLayer.fill (owes h K w made) P κ = CheckLayer.fill (owes h K w' made') P κ :=
  fill_congr (fun p hp => by rw [owes, owes, s.due _ _ (hP p hp).1 (hP p hp).2.1, (hP p hp).2.2]) κ
variable (hh : h.Fits) (hs : Seats h)
include hh hs
theorem pass_eq {x : Ask G} {P : PadLayer.Reply x × τ → Prop} {F : Pay G τ υ (PadLayer.Reply x)} {F' S made w t} (μ : PMF (CheckLayer.Kept G))
    (hP : Yields P (h.answer x w)) (hI : Seated S₀ (h.get w))
    (hF : ∀ o S t, P o → Seated (ran x o.1 S₀) (h.get o.2) → avg μ (fun κ => F o.1 ((S, κ), o.2) t) = F' o.1 ((S, made), o.2) t) :
    avg μ (fun κ => CheckLayer.mean (γ := PadLayer.Reply x) g (making h K loose) F (call (Low.pass x)) ((S, κ), w) t) =
      CheckLayer.mean (γ := PadLayer.Reply x) g (lating h K) F' (call (Low.pass x)) ((S, made), w) t := by
  simp only [mk_pass, lt_pass, val_avg]
  exact val_same g (yields_both hP (hs x w S₀ hI)) (fun o t e => hF o _ t e.1 e.2) t
theorem plain_eq {F : Pay G τ υ γ} {F'} (hF : Fills h K S₀ F F') {p : Prog (Low G) Low.Reply γ} (hp : Plain p) :
    Fills h K S₀ (fun (_ : Unit) z t => CheckLayer.mean g (making h K loose) F p z t) fun _ z t => CheckLayer.mean g (lating h K) F' p z t := by
  rintro _ S made w t P κ hP hI
  induction p generalizing S w t with
  | ret a => simp only [mean_ret]; exact hF a S made w t P κ hP hI
  | draw q k ih => simp only [mean_draw]; rw [avg_comm]; exact congrArg _ (funext fun b => ih b (hp b) S w t hP hI)
  | ask x k ih =>
    cases x with
    | pass x =>
      have := pass_eq (g := g) (K := K) (S := S) (made := made) (t := t) hh hs (CheckLayer.fill (owes h K w made) P κ) (hh.calm x w hp.1.1) hI
        (F := fun a z t => CheckLayer.mean g (making h K loose) F (k a) z t) (F' := fun a z t => CheckLayer.mean g (lating h K) F' (k a) z t)
        fun o S t e i => by
          rw [still_fill e (made' := made) fun p hp => ⟨id, (hP.2 p).1 hp, rfl⟩]
          exact ih o.1 (hp.2 _) S o.2 t (e.lists hP) (hp.1.2.ran o.1 S₀ ▸ i)
      exact (congrArg _ (funext fun κ => CheckLayer.mean_bind g _ F _ t (call (Low.pass x)) k)).trans
        (this.trans (CheckLayer.mean_bind g _ F' _ t (call (Low.pass x)) k).symm)
    | seats r => simp only [mean_ask, making, commits, lating, val_pure]; exact ih _ (hp.2 _) S w t hP hI
    | waive r j l => simp only [mean_ask, making, commits, lating, val_pure]; exact ih _ (hp.2 _) S w t hP hI
    | _ => exact hp.1.elim
theorem layer_eq (x : Ask G) (hx : Keyless x) (log : Log G) {F : Pay G τ υ (CheckLayer.Reply x × Log G)} {F'} (hF : Fills h K S₀ F F') :
    Fills h K S₀ (fun (_ : Unit) z t => CheckLayer.mean g (making h K loose) F (layer β K x log) z t)
      fun _ z t => CheckLayer.mean g (lating h K) F' (layer β K x log) z t := by
  rcases layer_cases K β x hx log with hp | ⟨r, j, y, rfl, hj, e⟩
  · exact plain_eq hh hs hF hp
  simp only [e, CheckLayer.mean_bind]
  refine plain_eq (g := g) (p := call (Low.pass look)) hh hs (fun v => plain_eq (g := g) (p := call (Low.seats r)) hh hs
    (fun P₀ S made w t P κ hP hI => ?_) ⟨trivial, fun _ => trivial⟩ ()) ⟨⟨trivial, trivial⟩, fun _ => trivial⟩
  rcases takes_cases (K r) (β r) r j y (v.1.1 r j) P₀ log with hp | ⟨hy, e⟩ | ⟨l, f, f', e, hp, hf⟩
  · exact plain_eq hh hs hF hp () S made w t P κ hP hI
  · simp only [e, CheckLayer.mean_bind]
    refine pass_eq hh hs (x := net r j y) _ (hh.second r j y w hy) hI fun o S t e i => ?_
    replace i : Seated S₀ (h.get o.2) := i
    split_ifs at e ⊢
    · have hn : (r, j) ∉ P := fun m => e.1 ((hP.2 _).1 m)
      simp only [CheckLayer.mean_map, mk_commit, lt_commit, loose, avg_bind', avg_map]
      rw [avg_comm]
      simp only [avg_comm (CheckLayer.fill ..)]
      rw [avg_comm]
      refine congrArg _ (funext fun u => ?_)
      rw [← hF _ S _ o.2 t ((r, j) :: P) κ ⟨List.nodup_cons.2 ⟨hn, hP.1⟩, fun p => ?_⟩ i, CheckLayer.fill, owes, avg_bind', avg_bind']
      · simp only [avg_map, fill_set hn, update_self]
        rw [still_fill e.2.2.2 (made' := update made r (update (made r) j u)) fun p hp => ⟨fun e' => hn (e' ▸ hp), (hP.2 p).1 hp, ?_⟩]
        · rfl
        · have : p ≠ (r, j) := fun e' => hn (e' ▸ hp)
          by_cases e1 : p.1 = r
          · rw [e1, update_self, update_of_ne fun e2 => this (Prod.ext e1 e2)]
          · rw [update_of_ne e1]
      · by_cases e' : p = (r, j)
        · subst e'; exact iff_of_true List.mem_cons_self e.2.1
        · rw [List.mem_cons, or_iff_right e', hP.2, e.2.2.2.pend _ _ e']
    · simp only [CheckLayer.mean_pure]
      rw [still_fill e (made' := made) fun p hp => ⟨id, (hP.2 p).1 hp, rfl⟩]
      exact hF _ S made _ t P κ (e.lists hP) i
  · simp only [e, CheckLayer.mean_bind]
    rcases hh.third r j l w with e | ⟨hp, φ, e, hφ, hs'⟩
    · refine pass_eq hh hs (x := net r j (.coms l)) _ (P := (· = ((none, none), w))) (by rw [e]; rfl) hI ?_
      rintro _ S t rfl -
      exact plain_eq hh hs hF hp () S made w t P κ hP hI
    · have hn : (r, j) ∉ P.erase (r, j) := hP.1.not_mem_erase
      have i (σ) : Seated S₀ (h.get (φ σ)) := by
        have y := hs (net r j (.coms l)) w S₀ hI
        obtain ⟨σ', y⟩ : ∃ σ', Seated S₀ (h.get (φ σ')) := by
          rcases e with ⟨σ', -, e⟩ | ⟨ν, e', -, e⟩ <;> rw [e] at y
          exacts [⟨σ', y⟩, ⟨e' 0, y 0⟩]
        exact hφ σ' σ ▸ seated_retag hh y σ
      refine (congrArg _ (funext fun κ => mk_pass _ S w t (net r j (.coms l)) _ κ)).trans
        (Eq.trans ?_ (lt_pass S w t (net r j (.coms l)) _ made).symm)
      simp only [e.val, hf, CheckLayer.mean_map, mk_opening, lt_opening, hφ, avg_const, ran]
      rw [fill_erase hP.1 ((hP.2 (r, j)).2 hp), owes, avg_bind', avg_bind']
      refine congrArg _ (funext fun ν => ?_)
      rw [avg_map]
      refine congrArg _ (funext fun b => ?_)
      rw [← hF _ S made _ t (P.erase (r, j)) (κ.set (r, j) (_, b)) ⟨hP.1.erase _, fun p => ?_⟩ (i _),
        ← still_fill (hs' _).2 (made := made) fun p hp => ⟨fun e' => hn (by cases e'; exact hp), (hP.2 p).1 (List.mem_of_mem_erase hp), rfl⟩,
        fill_set hn, avg_map, avg_map]
      · exact congrArg _ (funext fun κ => by rw [Kept.set_self κ (r, j)])
      · by_cases e' : p = (r, j)
        · subst e'; exact iff_of_false hn (hs' _).1
        · rw [List.mem_erase_of_ne e', hP.2, (hs' _).2.pend _ _ e']
theorem loose_eq {key : ι → ComKeys (eng G)} {β : Rings G ι → ℕ → Reading G} (fin : α → τ → υ → ℝ≥0∞) (B) (l : Rings G ι)
    (log : Log G) : Fills h (l.keys key) (l.map (·.1))
      (fun (_ : Unit) z t => worth g (making h · loose) β key (fun a z => fin a z.2) B l log z t)
      fun _ z t => worth g (lating h) β key (fun a z => fin a z.2) B l log z t := by
  induction B generalizing l log with
  | ret a => exact fun _ S made w t P κ _ _ => by simp only [worth_ret, avg_const]
  | draw q k ih =>
    intro _ S made w t P κ hP hI
    simp only [worth_draw]
    rw [avg_comm]; exact congrArg _ (funext fun b => ih b l log () S made w t P κ hP hI)
  | ask x k ih =>
    intro _ S made w t P κ hP hI
    obtain ⟨x, o⟩ := x
    by_cases hx : Keyless x
    · simp only [worth_keyless _ _ _ _ _ _ _ _ _ hx]
      exact layer_eq hh hs x hx log (fun r => ih r.1 l r.2 ()) () S made w t P κ hP hI
    rcases x with _ | _ | ⟨rid, a, u, out⟩
    iterate 2 exact (hx trivial).elim
    rcases o with _ | i
    · simp only [worth_none]; exact ih _ l log () S made w t P κ hP hI
    · simp only [worth_gate]
      refine pass_eq hh hs _ (hh.calm (.gate rid a u out) w trivial) hI fun o S t e j => ?_
      rw [still_fill e (made' := made) fun p hp => ⟨id, (hP.2 p).1 hp, rfl⟩]
      refine Eq.trans (congrArg (avg · _) (fill_congr (fun p hp => ?_) κ))
        (ih (o.1, []) _ log () S made o.2 t P κ (e.lists hP) (sets_gate l rid a u out i o.1 ▸ j))
      have lt : p.1 < l.length := by
        have := congrArg List.length hI.1
        rw [List.length_map, List.length_map] at this
        exact this ▸ ((hP.2 p).1 hp).1
      unfold owes Rings.keys
      split_ifs
      exacts [by rw [List.getElem?_append_left lt], rfl]
end MoulinUnaided.Whole.CheckKeys
