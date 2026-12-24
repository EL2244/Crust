import Moulin.Proof.Signer.U.ToldNest
open Common.Hop Moulin.Proof.Firm.Told Moulin.Proof.OneKey
noncomputable section
namespace Moulin.Proof.Firm
namespace Told
open Classical Function Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain
open Moulin.Proof.OneKey (fixed_second' avg_le_maps)
open Moulin.Proof.Chain.Dither (rd muOf pickOf fixed_digest fixed_steer ans)
open Moulin.Proof.Chain.Dither.OnCore (run run_f run_opens run_named run_unnamed run_use)
open Moulin.Proof.Chain.SetAt (blank)
open scoped ENNReal
attribute [local irreducible] least moved first pickOffset digest
variable (C : Caps) (g : Bytes → Out) (r : Row) (pk : PK)

def picksOf : Log → Picks
  | [] => []
  | ⟨.commit no i m aw sh, w⟩ :: t => ((pickOf g r pk.A blank (muOf g pk m blank) (digits w aw sh)).map fun p =>
      ((no, i), picked pk.A (muOf g pk m blank) (digits w aw sh) p)).toList ++ picksOf t
  | _ :: t => picksOf t
theorem given_holds (l t : Log) : ∀ G ∈ (fixed g (given (Proof.Chain.read blank) r pk l t)).support, ∀ e ∈ picksOf g r pk t,
    (∃ z, ⟨.release e.1.1 e.1.2, z⟩ ∈ l) → e.2 ∈ G := by
  induction t with
  | nil => exact fun _ _ _ h => nomatch h
  | cons x t ih =>
    rcases x with ⟨⟨no, a⟩ | ⟨no, i, m, aw, sh⟩ | ⟨no, i, c⟩ | ⟨no, i⟩, w⟩
    · exact ih
    · intro G hG e he closed
      simp only [given, fixed_bind, fixed_digest, fixed_steer, PMF.pure_bind, PMF.mem_support_bind_iff] at hG
      obtain ⟨rest, hr, hG⟩ := hG
      rw [(PMF.mem_support_pure_iff _ _).1 hG]
      rw [picksOf] at he
      rcases List.mem_append.1 he with h | h
      · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 h)
        rw [if_pos closed, hp]; exact List.mem_append_left _ List.mem_cons_self
      · split_ifs
        exacts [List.mem_append_right _ (ih rest hr e h closed), ih rest hr e h closed]
    · exact ih
    · exact ih
structure Lists (s : (Pair × State) × Log) (t : Book × Pair × State) : Prop where
  state : t.2 = s.1
  set : s.1.2.set = blank
  A : t.1.A = s.1.2.A
  named : t.1.named = s.1.2.named.map fun n => (n.1, s.1.2.pk n.2, s.1.2.T)
  picks : ∀ n ∈ s.1.2.named, t.1.picks = picksOf g n.1.row (s.1.2.pk n.2) s.2
  done : ∀ e ∈ t.1.done, ∃ z, ⟨.release e.1 e.2, z⟩ ∈ s.2
  empty : s.1.2.named = none → s.2 = [] ∧ t.1.picks = []
theorem real_set {s r pk T u x} : ∀ o ∈ (ans (code C .real s r pk T) g u x).support, o.2.2 = x.2 := by
  intro o ho
  simp only [ans, code, fixed_map, PMF.mem_support_map_iff] at ho
  obtain ⟨_, ⟨_ | y, -, rfl⟩, rfl⟩ := ho <;> rfl
theorem lists_step (x : Ask) {s t} (h : Lists g s t) : ∀ y ∈ (run C .real g x s.1).support,
    Lists g (y.2, added x y.1 s.2) (book g s.1.2.set y.2.2.set x y.1 t.1, y.2) := by
  obtain ⟨⟨s, A, T, named, tries, set⟩, l⟩ := s
  obtain ⟨⟨A', named', picks, done⟩, σ⟩ := t
  obtain ⟨-, e1, e2, e3, hp, hd, he⟩ := h
  dsimp only at e1 e2 e3 hp hd he
  subst e1 e2 e3
  intro y hy
  rcases x with z | ⟨cls, rho⟩ | u
  · rw [run_f] at hy; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
    exact ⟨rfl, rfl, rfl, rfl, hp, hd, he⟩
  · rcases named with _ | n
    · rw [run_opens] at hy; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
      obtain ⟨rfl, rfl⟩ := he rfl
      exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, hd, nofun⟩
    · rw [run_named] at hy; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
      exact ⟨rfl, rfl, rfl, rfl, hp, hd, he⟩
  rcases named with _ | n
  · rw [run_unnamed] at hy; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
    cases u <;> exact ⟨rfl, rfl, rfl, rfl, hp, hd, he⟩
  rw [run_use] at hy
  obtain ⟨⟨v, t', set'⟩, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  obtain rfl : set' = blank := real_set C g _ ho
  obtain rfl := hp n rfl
  have more {x} (e) (k : e ∈ done) : ∃ z, (⟨.release e.1 e.2, z⟩ : (u : Use) × u.Value) ∈ x :: l :=
    (hd e k).imp fun _ => List.mem_cons_of_mem _
  rcases v with _ | v
  · cases u <;> exact ⟨rfl, rfl, rfl, rfl, hp, hd, he⟩
  cases u with
  | release no i =>
    refine ⟨rfl, rfl, rfl, rfl, by rintro _ ⟨⟩; rfl, fun e k => ?_, nofun⟩
    rcases List.mem_cons.1 k with rfl | k
    exacts [⟨v, List.mem_cons_self⟩, more e k]
  | _ => exact ⟨rfl, rfl, rfl, rfl, by rintro _ ⟨⟩; rfl, more, nofun⟩
theorem lists_last (o : Claim) {s t} (h : Lists g s t) :
    fixed g ((· && decide (Guard false s.1)) <$> ending o s.1.2 s.2) true ≤ closing false g o t := by
  obtain ⟨⟨s, A, T, named, tries, set⟩, l⟩ := s
  obtain ⟨⟨A', named', picks, done⟩, σ⟩ := t
  obtain ⟨e0, e1, e2, e3, hp, hd, -⟩ := h
  dsimp only at e0 e1 e2 e3 hp hd
  subst e0 e1 e2 e3
  rcases named with _ | n
  · exact (PMF.pure_apply_of_ne false true (by decide)).le
  obtain rfl := hp n rfl
  obtain ⟨_ | f, gs⟩ := o
  · simp only [closing, Option.map_some, Option.elim_some, spotted_none, avg_pure]
    refine pure_ind fun k => ?_
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at k ⊢
    exact ⟨⟨.inr (k.1.resolve_left nofun), rfl⟩, k.2⟩
  have e := fixed_both g blank (State.pk ⟨A', T, some n, tries, blank⟩ n.2) (some f, gs)
  simp only [ending, Option.elim_some, wins, closing, Option.map_some, map_eq_bind, fixed_bind, bind_true, avg_bind']
  refine le_of_eq_of_le (congrArg (avg · _) e) (avg_le_avg fun x _ => ?_)
  refine (avg_le_avg fun G hG => ?_).trans (avg_const ..).le
  simp only [fixed_pure, avg_pure]
  refine pure_ind fun k => ?_
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at k ⊢
  refine ⟨⟨k.1.imp_left fun ⟨y, hy, k⟩ => ⟨y, hy, k.imp_left fun off e he ey c => off ?_⟩, rfl⟩, k.2⟩
  exact ey ▸ given_holds g _ _ l l G hG e he (hd _ c)
end Told
open Shared.Games Common Moulin.Proof.Chain Moulin.Proof.Firm.Told in
theorem judges (T : Tools) : Judges := fun C B => by
  rw [joined_eq, core, ← second_eq T]
  refine on_le _ (fun G => Firm.Told.Lists (Firm.Told.low G)) (fun G F F' h => ?_) (fun G x s t F F' e h => ?_) (fun G o s t e => ?_) B
  · rw [first_eq, fixed_second', fixed_map]
    refine avg_le_maps _ _ h fun y hy => ?_
    obtain ⟨s, e⟩ := start_support hy
    refine ⟨rfl, ?_⟩
    rw [e]; exact ⟨rfl, rfl, rfl, rfl, nofun, nofun, fun _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨b, σ⟩ := t
    obtain rfl : σ = s.1 := e.state
    rw [nest_eq, fixed_second', listing, fixed_map]
    exact avg_le_maps _ _ h fun y hy => ⟨rfl, lists_step C _ x e y hy⟩
  · rw [last_eq, fixed_second']; exact lists_last _ o e
end Moulin.Proof.Firm
