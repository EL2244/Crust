import Graupel.Outside.Witness.GameRun
import Graupel.Outside.Witness.GameMet
import Common.Hops.Proof.LawPlay
import Common.Tools.Law
/-! The controls: untrue bytes without (V), and forms that never pass a block -/
noncomputable section
namespace Graupel.Outside.Control
open Classical Finset Common Common.Threshold Form
open Function (update update_self update_of_ne)
open Graupel.Control hiding round asks Plays Conf Shape Player breaker round_all shape_start runs Runs signing Opened digestOf Won won
open Common.Hop (eval eval_bind eval_map eval_pure eval_call eval_each noDraw_bind noDraw_map noDraw_each noDraw_via noDraw_call)

section General
variable {Q Z α σ : Type} {R : Q → Type} {V : Z → Type} {g : (z : Z) → V z}
theorem sure_keeps {h : (x : Q) → σ → Prog Z V (R x × σ)} {Inv : σ → Prop} (hh : ∀ x s, Inv s → Sure g (h x s) fun r => Inv r.2)
    (p : Prog Q R α) {s} (hs : Inv s) : Sure g (p.serve h s) fun r => Inv r.2 := by
  induction p generalizing s with
  | ret a => exact hs
  | draw q k ih => exact fun b _ => ih b hs
  | ask x k ih => exact Sure.bind (p := h x s) (hh x s hs) fun r u => ih r.1 u
theorem sure_leaves {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) : Sure g p P := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ih _ (h _)
end General
variable {Λ : Form} {D : Finset Member} {C : Finset Party}

/-! ## Idle forms -/
open Counts in
theorem base_quiet {s : Graupel.State Λ.E} {r x} (h : ∀ o, x ≠ .coinOpeners o) :
    Leaves (fun z => ∀ rid y, z.1 ≠ .commitments rid y) (Graupel.step s r x) := by
  by_cases f : Fits (s.run r) x
  swap
  · rw [at_other f]; exact nofun
  rcases e : s.run r with _ | _ | _ | ⟨rid⟩ | _ | _ <;> rw [e] at f <;> cases x <;> try exact f.elim
  · rw [at_start e]
    split_ifs
    exacts [leaves_skip fun _ => leaves_skip fun _ => leaves_skip fun _ => leaves_skip fun _ => nofun, nofun]
  · rename_i S rid I msg
    by_cases h : ∃ t view b kept, s.batch rid = some (.ready t view b kept)
    swap
    · rw [at_sign' e fun t view b kept u => h ⟨t, view, b, kept, u⟩]; exact nofun
    obtain ⟨t, view, b, kept, h⟩ := h
    rw [at_sign e h]
    split_ifs
    exacts [leaves_skip fun _ => leaves_skip fun _ => leaves_skip fun _ => nofun, nofun]
  · rw [at_list e]
    split_ifs <;> exact nofun
  · exact (h _ rfl).elim
  · by_cases h : ∃ t kept, s.batch rid = some (.committed t kept)
    swap
    · rw [at_bodies' e fun t kept u => h ⟨t, kept, u⟩]; exact nofun
    obtain ⟨t, kept, h⟩ := h
    rw [at_bodies e h]
    split_ifs
    exacts [Hop.leaves_map _ fun _ => nofun, nofun]
  · rw [at_open e]
    split_ifs
    rotate_left
    · exact nofun
    · exact nofun
    refine leaves_skip fun c => ?_
    split_ifs
    exacts [nofun, leaves_skip fun _ => Hop.leaves_map _ fun _ => nofun]
  · rw [at_tell e]
    split_ifs
    exacts [leaves_skip fun _ => Hop.leaves_map _ fun _ => nofun, nofun, nofun]
theorem light_quiet (idle : #Λ.lists.outside < Λ.lists.n₁) {f x₀ keys test i r x} {u : Λ.State} (l : i ∈ Λ.light) :
    Sure (ψ f x₀ keys test) (Λ.move i r x u) fun z => ∀ rid y, z.1 ≠ .commitments rid y := by
  have base {x} (h : ∀ o, x ≠ .coinOpeners o) : Sure (ψ f x₀ keys test) (asBase u r x) fun z => ∀ rid y, z.1 ≠ .commitments rid y :=
    (sure_asBase (sure_leaves (base_quiet h))).mono fun _ v => v.1
  cases e : input u.base.secrets (x.map id Prod.fst) with
  | none => unfold move; rw [e]; exact nofun
  | some x' =>
  rcases x with c | ⟨x, y⟩
  · rw [move_command (c := c) e]
    refine base ?_
    rintro o rfl
    rcases c with _ | _ | ⟨_, _, _, _ | ⟨_, _⟩⟩ | _ | (_ | _) <;> simp [input] at e
  obtain rfl : x = x' := by cases x <;> first | exact Option.some.inj e | cases e
  rw [move_message (x := x) e, if_pos l]
  by_cases d : Departs Λ (u.base.run r) x
  swap
  · rw [light_other d]
    by_cases c : ∃ o, x = .coinOpeners o
    · obtain ⟨o, rfl⟩ := c
      refine (sure_asBase (Q := fun z => ∀ rid y, z.1 ≠ .commitments rid y) ?_).mono fun _ v => v.1
      rw [at_other (by cases h : u.base.run r <;> rw [h] at d <;> first | exact id | exact (d trivial).elim)]
      exact nofun
    · exact base fun o v => c ⟨o, v⟩
  rcases h : u.base.run r with _ | _ | ⟨t, _⟩ | _ | _ | _ <;> rw [h] at d <;> cases x <;> try exact d.elim
  · rw [light_coin h]
    split_ifs
    swap
    · exact nofun
    refine sure_skip fun | none => nofun | some _ => sure_skip fun _ => Sure.next (sure_eval (quiet_blocksPass ..)) ?_
    rw [eval_blocksPass, if_pos (show ¬ BlocksPass _ _ _ _ _ from fun b => absurd ((b 0).1.1.trans (card_filter_le ..)) (not_le.2 idle))]
    exact nofun
  · rw [light_open h d]
    split_ifs
    rotate_left
    · exact nofun
    · exact nofun
    refine sure_skip fun _ => ?_
    split_ifs
    · exact nofun
    refine sure_skip fun _ => ?_
    split_ifs
    exacts [sure_skip fun _ => sure_skip fun _ => nofun, nofun]
  · rw [light_tell h d]
    split_ifs
    rotate_left
    · exact nofun
    · exact nofun
    refine sure_skip fun _ => ?_
    split_ifs
    exacts [sure_skip fun _ => sure_skip fun _ => nofun, nofun]
theorem idle : Idle := fun Λ h => by
  refine ⟨fun C => ⟨.inl (by rwa [inter_univ]), fun _ _ => mem_univ _⟩, fun D C A => chance_zero _ fun g =>
    sure_map.2 (sure_play fun k K y _ => sure_keeps (Inv := fun w : Conf Λ D => ¬ ∃ i ∈ Λ.light, ∃ run x rid y n,
      Event.step (S := Λ.scheme D) i run x (Output.commitments rid y) n ∈ w.1.log.events) (fun x w u => ?_) _ (by simp [start]))⟩
  rcases x with z | ⟨i, run, x⟩ | i | ⟨i, x⟩
  · exact u
  · by_cases ok : ¬ w.1.log.Corrupt i ∧ (Λ.model D).allows w.1.log i run x ∧ (x.isLeft → ∀ t, ¬ w.1.log.Started i run t)
    · refine (answer_step (Q := fun z => i ∈ Λ.light → ∀ rid y, z.1 ≠ .commitments rid y) ok ?_).mono ?_
      · by_cases l : i ∈ Λ.light
        exacts [(light_quiet h l).mono fun _ v _ => v, sure_all _ fun _ v => (l v).elim]
      · rintro r ⟨o, q, -, log, -⟩ ⟨j, l, run', x', rid, y, n, m⟩
        rw [log] at m
        rcases List.mem_cons.1 m with e | m
        · cases e; exact q l _ _ rfl
        · exact u ⟨j, l, run', x', rid, y, n, m⟩
    · refine sure_map.2 ?_
      rw [Model.answer, if_neg ok]
      exact u
  · refine sure_map.2 ?_
    simp only [Model.answer]
    rw [if_neg fun v => v.1]
    exact u
  · refine sure_map.2 ?_
    simp only [Model.answer]
    split_ifs
    exacts [sure_map.2 (sure_all _ fun _ => u), u]

/-! ## Untrue bytes -/
theorem light_takes {f x₀ keys test r t string tid own L o y} {u : Λ.State} (run : u.base.run r = .coinOpened t string tid own L)
    (ok : On (· ∈ t.signers) o ∧ o u.base.secrets.id = some own)
    (fit : ∀ j ∈ t.signers, L j = some (f (.coinCommit tid j ((o j).getD 0))).1)
    (pass : BlocksPass test u.base.secrets.id t ((Λ.named x₀).hash (.batch tid L (coinOf f t tid L o))) y) :
    Sure (ψ f x₀ keys test) (Form.step u r (.coinOpeners o) y) fun z => z.2.took = (noted u t L (coinOf f t tid L o) y).took ∧
      z.2.base.secrets = u.base.secrets ∧ z.2.entries = u.entries := by
  rw [light_coin run, if_neg (not_not.2 ok)]
  refine Sure.next (sure_up (sure_toss fit)) ?_
  dsimp only
  refine Sure.next (sure_up (sure_hash _)) (Sure.next (sure_eval (quiet_blocksPass ..)) ?_)
  rw [eval_blocksPass, if_neg (not_not.2 pass)]
  refine sure_skip fun _ => ?_
  split_ifs
  exacts [sure_skip fun _ => ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩]
theorem never_forged {S : Type} {W : Vouchers S} (h : ∀ x y e i s w, W.test x y e i s w → e ∈ D) (X) : W.forged D C X = 0 := by
  refine chance_zero _ fun g => sure_skip fun k => Sure.bind (sure_keeps (Inv := fun b : W.Book => ∀ x ∈ b.2, x.1 ∈ D)
    (fun c b u => ?_) _ nofun) fun r u ⟨x, m, n, _⟩ => n (u x m)
  rcases c with z | ⟨e, s⟩ | ⟨e, i, s, w⟩
  · exact u
  · exact u
  · show ∀ x ∈ (Vouchers.Book.note b (.test e i s w) (W.test k.1 (k.2.2 i) e i s w)).2, x.1 ∈ D
    simp only [Vouchers.Book.note]
    split_ifs with ok
    · exact List.forall_mem_cons.2 ⟨h _ _ _ _ _ _ ok, u⟩
    · exact u
def toy : Parts where
  Rest := Unit
  Bounds := Unit
  eval _ _ := (0, (), ())
  fits _ := True
  value _ _ _ _ := 0
  reject _ _ _ _ := 0
  switch _ _ _ ct := ct
  scaled k m x := _root_.round ((2 : ℝ) ^ k * ((m : ℝ) * ((x.val : ℝ) / (Q : ℝ))))
  scaled_near k m x := ⟨0, by
    rw [Int.cast_zero, add_zero, abs_sub_comm]; exact (abs_sub_round _).trans (by norm_num)⟩
def mark (n : Fin 256) : Digest := fun _ => n
/-- A hash that names the label, and tells the half 0 from the others. -/
def naming : Hashed toy (Member → Party → Digest) → Digest
  | .group _ => mark 1 | .base (.task ..) => mark 2 | .base (.batch ..) => mark 3 | .base (.blocks ..) => mark 4 | .base _ => mark 10
  | .rest _ => mark 5 | .part c => if c = 0 then mark 6 else mark 7
  | .block d => if (d.halves 0).2 = mark 6 then mark 8 else mark 9
theorem one_ne : (1 : RQ) ≠ 0 := fun e => by
  have all (x : RQ) : x = 0 := by rw [← mul_one x, e, mul_zero]
  have := congrFun (coefficients.symm.injective ((all (coefficients.symm 1)).trans (map_zero _).symm)) 0
  exact absurd this (by decide +kernel : (1 : ZQ) ≠ 0)
theorem vouches_of {test : Λ.Test → Prop} {s words} (few : Λ.lists.n₁ ≤ #Λ.lists.outside) (zero : Λ.lists.n₂ = 0)
    (h : ∀ e ∈ Λ.lists.outside, ∃ w ∈ words e, test (e, s, w)) : Vouches test s words :=
  ⟨few.trans (card_le_card fun e m => by simp only [mem_filter]; exact ⟨m, mem_union_left _ m, h e m⟩), zero ▸ Nat.zero_le _⟩
theorem withoutV : WithoutV := by
  refine ⟨toy, naming, (fun _ => (0, 1), (), ()), fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun tag prf ahead D n₁ high few => ?_⟩
  intro Λ A
  let t : Task := ⟨{0}, 0⟩
  let B : Λ.Block := (fun _ => (0, 1), (), ())
  have ends (g) : Sure g (Λ.play D ∅ A) fun r => ∃ k K L coin words, Fair g k K ∧ r.2.1.shared = (k, []) ∧
      (∀ j ≠ 0, (r.2.1.state j : Λ.State).took = []) ∧ let u : Λ.State := r.2.1.state 0
      u.took = [(⟨t, L, coin, .block 0⟩, .inl (whole B words))] ∧ u.base.secrets.table = K.table ∧ u.entries = k.1 := by
    refine sure_play fun k K _ fair => plays_shown ((plays_tossing (t := t) (k := k) fair le_rfl fun j m => by
      rw [mem_singleton.1 m]; exact ⟨Nat.one_pos, notMem_empty _⟩).bind ?_)
    rintro ⟨⟨L, o, coin⟩, w⟩ ⟨sh, shared, rest, ono, fit, ecoin, tossed⟩
    dsimp only at sh shared rest ono fit ecoin tossed ⊢
    subst ecoin
    refine Plays.bind (round_all (S := {0}) (m' := 1) (Q := fun j z => ∃ words, z.2.took = [(⟨t, L, coinOf (left g) t (tidOf k K t) L o, .block 0⟩,
        .inl (whole B words))] ∧ z.2.base.secrets.table = K.table ∧ z.2.entries = k.1) sh (by omega) (fun _ _ => notMem_empty _) le_rfl
      (by omega) (fun _ u => by cases u) fun j m => ?_) ?_
    · have h := tossed j m
      obtain ⟨string, own, run, e⟩ := h.run
      obtain rfl := mem_singleton.1 m
      refine sure_light (congrArg (·.1) shared) h.entries rfl m ((light_takes (f := left g) (x₀ := k.1) run ⟨ono, by rw [h.secrets]; exact e⟩ fit
        fun b => ⟨vouches_of few rfl fun e m => ?_,
          fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩).mono fun z u => ⟨_, u.1.trans (by unfold noted; rw [h.took]; rfl),
            by rw [u.2.1, h.secrets]; rfl, u.2.2.trans h.entries⟩)
      have := served.1 _ tag (fun e i => e ∈ D ∧ i.val < 1 ∧ e ≠ member i) e 0
        ⟨m, Nat.one_pos, fun c => absurd (high e m) (by rw [c]; decide)⟩ k fair.law
      simp only [givenOf, whole, Vouchers.shown, tidOf, fair.handle]
      rw [if_pos (show e ∈ D from m)]
      exact this _
    rintro ⟨r, v⟩ ⟨-, shared', yes, no, -⟩
    obtain ⟨_, -, ⟨words, u⟩, -⟩ := yes 0 (mem_singleton_self _)
    exact ⟨k, K, L, _, words, fair, shared'.trans shared, fun j n => by
      rw [(no j (mt mem_singleton.1 n)).2]; exact rest j (mt mem_singleton.1 n), u⟩
  refine ⟨fun p => p.1.elim (fun c => absurd c (by rw [inter_self]; exact not_lt.2 few)) (Nat.not_lt_zero _),
    chance_one _ fun g => (ends g).bind ?_, ?_, never_forged (W := Λ.W) (fun _ _ _ _ _ _ u => by exact u.1.1) _⟩
  · rintro r ⟨k, K, L, coin, words, -, -, -, took, table, -⟩
    refine (Sure.via (g := left g) (g' := g) (r := fun z => call (Sum.inl z)) (fun _ => rfl) (eval_untrue _)).mono fun _ e => e.mpr ⟨0, fun tidy => ?_⟩
    have := tidy _ (took ▸ List.mem_cons_self)
    have e' : out (Λ := Λ) (left g) (r.2.1.state 0 : Λ.State).base.secrets.table ⟨t, L, coin, .block 0⟩ = some (.inl (0, (), ())) :=
      out_block (t := t) coin 0
    dsimp only at this
    rw [e'] at this
    exact one_ne (this.2.1 0)
  · unfold Form.collision odds Form.toCollision
    rw [Hop.fixed_map, Hop.fixed_aside, Hop.raise_lower, ← Env.law_random, (PMF.apply_eq_zero_iff _ _).2, ENNReal.toReal_zero]
    intro m
    obtain ⟨a, m, e⟩ := (PMF.mem_support_map_iff _ _ _).1 m
    have : a = none := law_sure dist (P := (· = none)) (fun g => (ends g).bind ?_) a m
    · simp [this] at e
    rintro r ⟨k, K, L, coin, words, fair, shared, rest, took, table, entries⟩
    refine Sure.next (sure_eval (noDraw_each fun _ => quiet_mapM (fun _ => noDraw_map _ (noDraw_via (quiet_evaluate _ _)
      fun _ => by exact noDraw_call _)) _)) ?_
    let task : Hashed Λ.V Λ.W.Entries := .base (.task (mark 1) t)
    let batch : Hashed Λ.V Λ.W.Entries := .base (.batch (mark 2) L coin)
    let back (d : Digest) : Hashed Λ.V Λ.W.Entries := match (d 0).val with
      | 1 => .group (own Λ k K) | 2 => task | 3 => batch | 4 => .base (.blocks (mark 3) [mark 8]) | 5 => .rest () | 6 => .part 0 | 7 => .part 1
      | 8 => .block ⟨fun _ => (mark 6, mark 6), mark 5, ()⟩ | _ => .block ⟨fun _ => (mark 6, mark 7), mark 5, ()⟩
    have zero : naming (.part 0) = mark 6 := if_pos rfl
    have one : naming (.part 1) = mark 7 := if_neg one_ne
    have d₀ : Λ.digests (0, (), ()) = ⟨fun _ => (mark 6, mark 6), mark 5, ()⟩ := by
      simp only [digests, both]; congr; funext; exact congrArg₂ _ zero zero
    have d₁ : Λ.digests B = ⟨fun _ => (mark 6, mark 7), mark 5, ()⟩ := by
      simp only [digests, both]; congr; funext; exact congrArg₂ _ zero one
    have h₀ : naming (.block ⟨fun _ => (mark 6, mark 6), mark 5, ()⟩) = mark 8 := by simp only [naming, if_true]
    have h₁ : naming (.block ⟨fun _ => (mark 6, mark 7), mark 5, ()⟩) = mark 9 := by
      simp only [naming]; exact if_neg fun e => absurd (congrFun e 0) (show (7 : Fin 256) ≠ 6 by decide)
    refine List.find?_eq_none.2 fun x m => ?_
    suffices all : ∀ y ∈ r.2.1.shared.2 ++ (List.ofFn (eval g (each 128 fun i => let s : Λ.State := r.2.1.state i
        s.took.mapM fun x => (·.1 ++ Λ.parts (x.2.map (·.block) id)) <$> (Λ.evaluate ⟨s.base.secrets.table.toPublished, Λ.T, Λ.N,
          Λ.lists, s.entries⟩ x.1).via fun z => call (Sum.inl z)))).flatten.flatten, back (Λ.hash y) = y by
      obtain ⟨a, b⟩ := List.mem_product.1 m
      have same (e : Λ.hash x.1 = Λ.hash x.2) : x.1 = x.2 := (all _ a).symm.trans (e ▸ all _ b)
      have self (y : Hashed Λ.V Λ.W.Entries) : ¬ y.Apart y := by cases y <;> exact fun h => h rfl
      exact fun u => self x.2 (by have := (of_decide_eq_true u).1; rwa [same (of_decide_eq_true u).2] at this)
    intro y m
    rw [shared, List.nil_append, eval_each] at m
    obtain ⟨l, m, my⟩ := List.mem_flatten.1 m
    obtain ⟨l', m, ml⟩ := List.mem_flatten.1 m
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 m
    by_cases n : i = 0
    swap
    · simp only [rest i n] at ml; cases ml
    subst n
    simp only [took, table, entries, eval_mapM, List.map, List.mem_singleton, eval_map, Hop.eval_via, eval_call] at ml
    subst ml
    have ev : (eval (left g) (Λ.evaluate (own Λ k K) ⟨t, L, coin, .block 0⟩)).1 =
        [.group (own Λ k K), task, batch, .base (.blocks (mark 3) [mark 8])] ++ Λ.parts (.inl (0, (), ())) := by
      unfold evaluate
      rw [eval_bind, fair.loads, eval_bind, eval_blocks, eval_bind, eval_pure, ← h₀, ← d₀]
      rfl
    rw [show eval (fun z => g (.inl z)) _ = eval (left g) _ from rfl, ev] at my
    have parts₀ (b : Λ.Block) (z) (mz : z ∈ Λ.parts (.inl b)) : z = .block (Λ.digests b) ∨ z = .rest () ∨ ∃ j, z = .part (b.1 j).1 ∨ z = .part (b.1 j).2 := by
      simp only [parts, List.cons_append, List.mem_cons, List.mem_append, List.mem_ofFn] at mz
      rcases mz with e | e | ⟨j, e⟩ | ⟨j, e⟩
      exacts [.inl e, .inr (.inl e), .inr (.inr ⟨j, .inl e.symm⟩), .inr (.inr ⟨j, .inr e.symm⟩)]
    have b₆ : back (Λ.hash (.part 0)) = .part 0 := by rw [show Λ.hash (.part 0) = mark 6 from zero]; rfl
    rcases List.mem_append.1 my with my | my
    · rcases List.mem_append.1 my with my | my
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at my
        rcases my with rfl | rfl | rfl | rfl <;> rfl
      · rcases parts₀ _ _ my with rfl | rfl | ⟨j, rfl | rfl⟩
        exacts [by rw [d₀, show Λ.hash _ = mark 8 from h₀]; rfl, rfl, b₆, b₆]
    · rcases parts₀ B _ my with rfl | rfl | ⟨j, rfl | rfl⟩
      exacts [by rw [d₁, show Λ.hash _ = mark 9 from h₁]; rfl, rfl, b₆, by rw [show Λ.hash _ = mark 7 from one]; rfl]
end Graupel.Outside.Control
