import Graupel.Adaptive.Whole.Proof.MirrorOuterRare
import Graupel.Moves.Proof.OuterCode
/-! # Across resharing under adaptive corruption: the players over the real stores simulate the game -/
noncomputable section
namespace Graupel.Reshare.Moves.Outside
open Classical Finset Function Common Common.Threshold Common.Hop
open Common (Game avg avg_pure)
open Graupel.Falls.Mirror (pure_le leaves_fixed)
open Graupel.Proof.Text (map_twice map_then then_map then_assoc leaves_serve leaves_then lazy_of_fixed)
open Graupel.Reshare.AfterKeygen (machines title)
open Graupel.Tamper.Release (Test)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {α σ : Type} (F : Prims E L kem.CT) (S : Source) (test : Test E) (pass : Keys → Bool)
  (G : (z : Query kem.CT) → z.Ans)
attribute [local irreducible] Tamper.Short rings

/-- The stores know the corrupted machines, and the list holds the first key of each other machine. -/
structure Tied (w : Log (scheme F)) (roll : Roll L kem) (v : Vault L kem) : Prop where
  (fallen : ∀ i, i ∈ v.fallen ↔ w.Corrupt i) (keys : ∀ i ∉ v.fallen, roll.1 i = v.keys i)
/-- The states st of the game are those of the players with the stores, and each is the history of its machine. -/
structure Fits (g : Players F) (v : Vault L kem) (st : Seat L → Machine E L kem × List (Machine E L kem)) : Prop where
  (tied : Tied F g.log g.roll v) (clean : Clean F g.handle g.trace) (now : ∀ i, (st i).1 = (g.core i, v.ring i))
  (past : ∀ i, Hop.eval G (history F (g.start i, v.start i) (g.past i)) = st i) (seat : ∀ i, (g.start i).seat = i)
  (table : ∀ i, (g.core i).table = g.log.pub.1)
/-- The state of the game and that of the players, before and after the change. -/
inductive Rel : Real F → Flat F → Prop
  | before (a) (w : Waiting F) (v) (T : Table) : fill 0 T = fill 0 w.κ.table → Tied F w.log w.roll v →
      Rel ((w.κ.table.pk, w.x), ⟨a, false, w.κ, none, ⟨w.log, first F (w.log.pub.2, v.start) T 0 w.x, w.roll⟩, [], []⟩) (.inl (a, w), v)
  | after (g : Players F) (v x st formed) : Fits F G g v st →
      Rel ((g.log.pub.1.pk, x), ⟨true, true, g.κ, g.handle, ⟨g.log, st, g.roll⟩, g.record, formed⟩) (.inr (pass g.κ, g), v)
/-- The game is lost once a share is stored under the picked handle. -/
def Lost (s : Real F) : Prop := s.2.changed ∧ ∃ d ∈ s.2.handle, d ∈ s.2.formed
/-- The players' event holds once their trace is bad. -/
def Won (t : Flat F) : Prop := ∃ b g, t.1 = .inr (b, g) ∧ Bad F g.trace
abbrev Post (y : Call F S) (a : Replies F S y × Real F) (b : Replies F S y × Flat F) : Prop :=
  (a.1 = b.1 ∧ Rel F pass G a.2 b.2) ∨ Lost F a.2 ∨ Won F b.2
variable {F G} in
theorem Tied.kept {w roll v v'} (h : Tied F w roll v) (k : Kept v v') : Tied F w roll v' :=
  ⟨k.fallen ▸ h.fallen, by rw [k.fallen, k.keys]; exact h.keys⟩
variable {F G} in
theorem Tied.after {w roll v} (h : Tied F w roll v) (x) : Tied F w (roll.after w.Corrupt x) v := by
  refine ⟨h.fallen, fun i m => ?_⟩
  rcases x with ⟨s, k⟩ | P
  · simp only [Roll.after]
    split_ifs with c
    · exact (update_of_ne (by rintro rfl; exact m ((h.fallen _).2 c.1)) ..).trans (h.keys i m)
    · exact h.keys i m
  · exact h.keys i m
variable {F G} in
theorem Tied.fall {w roll v v' i} (h : Tied F w roll v) (a : v'.keys = v.keys) (b : v'.fallen = insert i v.fallen) :
    Tied F (w.add (.corrupt i)) roll v' := by
  refine ⟨fun j => ?_, fun j m => a ▸ h.keys j fun n => m (b ▸ mem_insert_of_mem n)⟩
  rw [b, mem_insert, h.fallen]
  exact ⟨fun m => m.elim (fun e => e ▸ List.mem_cons_self ..) (List.mem_cons_of_mem _), fun m => (List.mem_cons.1 m).imp_left fun e => by cases e; rfl⟩
theorem eval_fall (i share) (v : Vault L kem) : ∃ v', direct F (.inl (.fall i share)) v = pure (v.start i, v') ∧ v'.keys = v.keys ∧
    v'.start = v.start ∧ v'.ring = v.ring ∧ v'.fallen = insert i v.fallen :=
  ⟨_, rfl, by cases v.origin i <;> exact ⟨rfl, rfl, rfl, rfl⟩⟩
theorem fixed_fed {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (c : Core E L) (r) (x : Input' L kem)
    (h : (y : Ask E L kem.CT) → σ → Prog Z V (y.Ans × σ)) (s) :
    fixed g ((c.step r x).serve h s) = (unif Seed).bind fun u => fixed g ((fed u (c.step r x)).serve h s) := by
  rcases (step_fed c r x).2 with ⟨n, -⟩ | ⟨-, e, -⟩
  · simp only [fed_quiet n, PMF.bind_const]
  · exact congrArg (fun p : Reshare.Steps E L kem.CT _ => fixed g (p.serve h s)) e
theorem fixed_asks {p : Prog (Query kem.CT) Query.Ans α} (n : NoDraw p) (v) : ∃ v',
    fixed G ((p.via oracles).serve (direct F) v) = .pure (Hop.eval G p, v') ∧ Kept v v' ∧ v'.ring = v.ring := by
  have e := eval_asks F G p v
  refine ⟨_, ?_, e.2⟩
  rw [fixed_eval G (noDraw_serve (noDraw_via n fun z => by cases z <;> exact noDraw_call _) (noDraw_direct F) _), ← e.1]
theorem fixed_oracle (z : Query kem.CT) (v) : ∃ v',
    fixed G ((oracles z).serve (direct F) v) = .pure (G z, v') ∧ Kept v v' ∧ v'.ring = v.ring :=
  via_call (h := oracles) z ▸ fixed_asks F G (noDraw_call z) v
theorem below_pure {β : Type} {p : PMF α} {p' : PMF β} {a b} {P : α → β → Prop} (e : p = .pure a) (e' : p' = .pure b) (h : P a b) :
    Below p p' P := fun Φ Φ' le => by rw [e, e', avg_pure, avg_pure]; exact le _ _ h
theorem answer_ideal (c x) (g : Config (scheme F)) : (model F).answer (.ideal c x) g =
    pure ((enrol F g.log c x g.shared).1, { g with shared := (enrol F g.log c x g.shared).2 }) := by
  rw [Model.answer]; unfold enrol; split_ifs <;> rfl
variable {F} in
theorem Tied.enrol {w roll v} (h : Tied F w roll v) (c x) : Tied F w (enrol F w c x roll).2 v := by
  unfold Moves.enrol; split_ifs; exacts [h.after x, h]

/-! ## Before the change -/
theorem before_le (y : Call F S) (a w v T) (same : fill 0 T = fill 0 w.κ.table) (tied : Tied F w.log w.roll v) :
    Below (fixed G (hosting F S test y ((w.κ.table.pk, w.x), ⟨a, false, w.κ, none, ⟨w.log, first F (w.log.pub.2, v.start) T 0 w.x, w.roll⟩, [], []⟩)))
      (fixed G (moving F S test pass y (.inl (a, w), v))) (Post F S pass G y) := by
  have stay := Rel.before (pass := pass) (G := G) a w v T same tied
  rcases y with ((z | _ | i | ⟨c, x⟩) | d) | c
  · obtain ⟨v', e, k, -⟩ := fixed_oracle F G z v
    refine below_pure rfl (by rw [moving_early, waiting, serve_map, fixed_map, e, PMF.pure_map, PMF.pure_map]) (.inl ⟨rfl, ?_⟩)
    exact k.start ▸ .before a w v' T same (tied.kept k)
  · exact below_pure rfl rfl (.inl ⟨rfl, stay⟩)
  · by_cases bad : w.log.Corrupt i
    · exact below_pure (by simp only [hosting, answer, early, Model.answer, bad, not_true, and_false, if_false]; rfl)
        (by rw [moving_early, waiting, if_neg (not_not.2 bad)]; exact PMF.pure_map ..) (.inl ⟨rfl, stay⟩)
    · obtain ⟨v', e, keys, start, -, fallen⟩ := eval_fall F i 0 v
      have e' : (door (.fall i 0)).serve (direct F) v = pure (v.start i, v') := (Proof.Text.bind_done _).trans e
      refine below_pure (by simp only [hosting, answer, early, Model.answer, model, bad, not_false_iff, and_self, if_true]; rfl)
        (by rw [moving_early, waiting, if_pos bad, serve_map, e']; exact PMF.pure_map ..) (.inl ⟨congrArg some ?_, ?_⟩)
      · simp only [bare, first, machines, cores]
        split_ifs <;> simp only [Option.map, same] <;> rfl
      · exact start ▸ .before a { w with log := w.log.add (.corrupt i) } v' T same (tied.fall keys fallen)
  · refine below_pure (by simp only [hosting, answer, early, answer_ideal]; rfl) rfl (.inl ⟨rfl, ?_⟩)
    exact .before a { w with roll := (enrol F w.log c x w.roll).2 } v T same (tied.enrol c x)
  · cases a
    · exact below_pure rfl rfl (.inl ⟨rfl, stay⟩)
    refine below_pure rfl rfl (.inl ⟨rfl, ?_⟩)
    have bad : (· ∈ v.fallen) = w.log.Corrupt := funext fun i => propext (tied.fallen i)
    let t := d.table w.κ.table; let c := machines F w.log.pub.2 t (F.hash (title d.handle t)) (w.x + d.shares)
    let ring s := picked w.log.Corrupt d.keys s (v.start s)
    have := Rel.after (pass := pass) (G := G) ⟨d.moved w.κ, d.handle, { w.log with pub := (t, w.log.pub.2) }, w.roll, c, c, fun _ => [], .start, [],
      ⟨[title d.handle t], []⟩⟩ { v with ring := ring, start := ring } w.x (fun s => ((c s, ring s), [])) []
      ⟨⟨tied.fallen, tied.keys⟩, fun _ _ _ _ m => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    · rw [if_pos ⟨rfl, nofun⟩, bad]; exact this
    · revert m; unfold title; cases d.handle <;> exact fun m => nomatch List.mem_singleton.1 m
  · cases a
    · exact below_bind (S.draw c w.κ) fun y => below_pure rfl rfl (.inl ⟨rfl, .before true { w with κ := withParts w.κ y } v T same tied⟩)
    · exact below_pure rfl rfl (.inl ⟨rfl, stay⟩)

/-! ## After the change -/
theorem hosting_late (x c a κ h g l f) : fixed G (hosting F S test (.inl (.inl x)) (c, ⟨a, true, κ, h, g, l, f⟩)) =
    (fixed G ((model F).answer x g)).map fun r => (r.1, c, ⟨a, true, κ, h, r.2, entries F test κ (fun i => (g.state i).1.1) x r.1 ++ l,
      handles F (fun i => (g.state i).1.1) x r.1 ++ f⟩) := (congrArg _ (map_twice ..)).trans (fixed_map ..)
variable {F G} in
theorem Fits.step {g v st} (h : Fits F G g v st) {i r y u hist l v'} (e : st i = ((g.core i, v.ring i), hist)) :
    let a := Hop.eval G ((fed u ((knowing F (rolled F g y).1 (g.core i)).step r y)).serve (answers F (rolled F g y).1 i.2) (v.ring i))
    Clean F g.handle l → Kept v v' → v'.ring = update v.ring i a.2 →
    Fits F G (stepped F test g i r y u (a.1, l)) v' (update st i ((a.1.2, a.2), (g.core i, v.ring i) :: hist)) := by
  intro a clean kept ring
  have tied := (h.tied.after (.inr (told y))).kept kept
  have keeps : a.1.2.table = (g.core i).table := leaves_eval G (leaves_serve (leaves_fed (step_table _ r y) u) _ _)
  refine ⟨⟨fun j => (tied.fallen j).trans ⟨List.mem_cons_of_mem _, fun m => (List.mem_cons.1 m).resolve_left nofun⟩, tied.keys⟩, clean,
    fun j => ?_, fun j => ?_, h.seat, fun j => ?_⟩
  all_goals by_cases m : j = i
  · subst m; simp only [ring, stepped, update_self]
  · simp only [ring, stepped, update_of_ne m]; exact h.now j
  · subst m; simp only [stepped, update_self, history, eval_bind, eval_map, kept.start, h.past, e, h.seat]; rfl
  · simp only [stepped, update_of_ne m, kept.start]; exact h.past j
  · subst m; simp only [stepped, update_self]; exact keeps.trans (h.table j)
  · simp only [stepped, update_of_ne m]; exact h.table j
theorem after_le (y : Call F S) (g v x st formed) (h : Fits F G g v st) :
    Below (fixed G (hosting F S test y ((g.log.pub.1.pk, x), ⟨true, true, g.κ, g.handle, ⟨g.log, st, g.roll⟩, g.record, formed⟩)))
      (fixed G (moving F S test pass y (.inr (pass g.κ, g), v))) (Post F S pass G y) := by
  have stay (f) := Rel.after (pass := pass) g v x st f h
  rcases y with ((z | ⟨i, r, y⟩ | i | ⟨c, y⟩) | d) | c
  · obtain ⟨v', e, k, ring⟩ := fixed_oracle F G z v
    refine below_pure rfl (by rw [moving_late, playing, serve_map, fixed_map, fixed_map, e, PMF.pure_map, PMF.pure_map]) (.inl ⟨rfl, ?_⟩)
    exact .after g v' x st _ ⟨h.tied.kept k, h.clean, ring ▸ h.now, k.start ▸ h.past, h.seat, h.table⟩
  · have core : (fun i => (st i).1.1) = g.core := funext fun i => congrArg Prod.fst (h.now i)
    rw [hosting_late, answer_step]
    erw [moving_step]
    dsimp only
    rw [core]
    split_ifs with ok
    swap
    · refine below_pure (PMF.pure_map ..) rfl (.inl ⟨rfl, ?_⟩)
      have : entries F test g.κ g.core (.step i r y) none = [] := by unfold entries; split <;> first | rfl | contradiction
      erw [this]; exact stay _
    obtain ⟨hist, e⟩ : ∃ hist, st i = ((g.core i, v.ring i), hist) := ⟨_, Prod.ext (h.now i) rfl⟩
    let roll := rolled F g y; let c := knowing F roll.1 (g.core i); let l := traced F g y
    have tied : Tied F g.log roll v := h.tied.after _
    rw [e]
    erw [fixed_bind, Proof.Text.fixed_sample, PMF.pure_bind, fixed_map, PMF.map_comp, fixed_fed, PMF.map_bind]
    refine below_bind _ fun u => ?_
    have nd := (step_fed c r y).1 u
    refine below_pure (by erw [fixed_eval G (noDraw_serve nd (noDraw_answers F _ _) _), PMF.pure_map])
      (by erw [fixed_map, fixed_eval G (noDraw_serve (noDraw_serve nd (noDraw_serving F _ _ _ _) _) (noDraw_direct F) _), PMF.pure_map]) ?_
    rcases step_picks F g.handle g.core i r y c rfl (g.core i).table.pk u with quiet | hit
    swap
    · obtain ⟨d, m, n⟩ := leaves_eval G (leaves_serve hit (answers F roll.1 i.2) (v.ring i))
      exact .inr (.inl ⟨rfl, d, m, List.mem_append_left _ n⟩)
    have clean : Clean F g.handle l := fun d m view lists n => (List.mem_append.1 n).elim
      (fun n => by obtain ⟨_, -, n⟩ := List.mem_map.1 n; cases n) (h.clean d m view lists)
    have code := eval_code F g.handle i roll.1 (g.marks.holds i) G _ quiet l v clean tied.keys
    revert code
    generalize Hop.eval G (Prog.serve (direct F) _ v) = b
    rintro (bad | ⟨same, clean, kept, ring⟩)
    · exact .inr (.inr ⟨_, _, rfl, bad⟩)
    obtain ⟨⟨_, l'⟩, v'⟩ := b
    cases same
    rw [h.table i]
    exact .inl ⟨rfl, .after (stepped F test g i r y u (_, l')) v' x _ _ (h.step test e clean kept ring)⟩
  · by_cases bad : g.log.Corrupt i
    · exact below_pure (by simp only [hosting, answer, Model.answer, bad, not_true, and_false, if_false]; rfl)
        (by rw [moving_late, playing, if_neg (not_not.2 bad)]; rfl) (.inl ⟨rfl, stay _⟩)
    · obtain ⟨v', e, keys, start, ring, fallen⟩ := eval_fall F i (shareOf (g.core i)) v
      have e' : (door (.fall i (shareOf (g.core i)))).serve (direct F) v = pure (v.start i, v') := (Proof.Text.bind_done _).trans e
      obtain ⟨v'', e'', k, ring'⟩ := fixed_asks F G (noDraw_history F (g.start i, v.start i) (g.past i)) v'
      refine below_pure (by simp only [hosting, answer, Model.answer, model, bad, not_false_iff, and_self, if_true]; rfl)
        (by rw [moving_late, playing, if_pos bad, Proof.Text.serve_then, e', pure_bind, serve_map, fixed_map, fixed_map]
            erw [e'', PMF.pure_map, PMF.pure_map])
        (.inl ⟨congrArg some (h.past i).symm, ?_⟩)
      exact .after { g with log := g.log.add (.corrupt i) } v'' x st _ ⟨(h.tied.fall keys fallen).kept k, h.clean,
        (ring'.trans ring).symm ▸ h.now, (k.start.trans start).symm ▸ h.past, h.seat, h.table⟩
  · refine below_pure (by simp only [hosting, answer, answer_ideal]; rfl) rfl (.inl ⟨rfl, ?_⟩)
    exact .after { g with roll := (enrol F g.log c y g.roll).2 } v x st _ ⟨h.tied.enrol c y, h.clean, h.now, h.past, h.seat, h.table⟩
  all_goals exact below_pure rfl rfl (.inl ⟨rfl, stay _⟩)
end Graupel.Reshare.Moves.Outside
