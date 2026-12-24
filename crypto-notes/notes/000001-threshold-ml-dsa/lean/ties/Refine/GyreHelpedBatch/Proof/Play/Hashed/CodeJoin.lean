import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeKey
/-! # From the steps to the whole game -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
open scoped ENNReal
variable {c : Scene} {α β : Type}

theorem sim_support {R : α → β → Prop} {p : Pg α} {p' : Pg β} (h : ∀ a ∈ (lawOf p).support, ∀ b ∈ (lawOf p').support, R a b) : Sim R p p' :=
  fun F F' _ hF => by
    rw [one_mul, add_zero]
    calc mean (lawOf p) F = mean (lawOf p') (fun _ => mean (lawOf p) F) := (mean_const _ _).symm
      _ ≤ _ := mean_mono _ fun b hb => (mean_mono _ fun a ha => hF a b (h a ha b hb)).trans (mean_const _ _).le
theorem under_bind' (u) (p : Reads c α) (f : α → Reads c β) : under u (p >>= f) = under u p >>= fun a => under u (f a) := via_bind ..
theorem mem_pure {a b : α} (h : a ∈ (lawOf (pure b : Pg α)).support) : a = b := by
  rwa [lawOf, Env.law_pure, PMF.mem_support_pure_iff] at h
theorem runs_of {u} {p : Reads c α} {a} (h : a ∈ (lawOf (under u p)).support) : Runs u true p a := by
  induction p with
  | ret b => exact (mem_pure h).symm
  | draw l k ih =>
    rw [show lawOf (under u (.draw l k)) = l.bind fun b => lawOf (under u (k b)) from Env.law_sample_seq _ _ _] at h
    obtain ⟨b, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    exact ⟨b, ih b h⟩
  | ask x k ih => exact ⟨_, fun _ => rfl, ih _ h⟩

/-- The lot of a draw. -/
def lotOf (named : Keys c) (γ : (z : Seat c) → z.V) : Lot c := ⟨named, valueOf γ, keysOf named fun x y r => γ (.inr (r, x, y))⟩
variable {named : Keys c} {γ : (z : Seat c) → z.V}
theorem lot_g : (lotOf named γ).g = fun z => γ (.inl z) := by
  funext z
  cases z with
  | val z =>
    funext i
    show lead _ _ i = _
    unfold lead
    split_ifs with h
    · exact dif_pos i.2
    · rfl
  | _ => rfl
theorem lot_sound : (lotOf named γ).Sound := by
  refine ⟨fun r x y h => (if_pos h).trans (if_pos h).symm, fun r x y hx hy => ?_, fun r z x y e hx hy => ?_⟩
  · simp only [lotOf, keysOf, hx, hy, or_self, if_false]
    rw [min_comm, max_comm]
  · have k : (lotOf named γ).key r x y = γ (.inr (seatOf r z.inp)) := by
      have : seatOf r z.inp = (r, min (party c x) (party c y), max (party c x) (party c y)) := by rw [seatOf, e]
      rw [this]; simp only [lotOf, keysOf, hx, hy, or_self, if_false]
    rw [k, lot_g]
    cases z <;> rfl

variable {D : Lot c} {ω : Table c.p lock}
theorem perform_keeps (key g) (a h v) (st : State c) {note} (hn : ∀ v x s, (note v x s).record = s.record ∧ (s.void → (note v x s).void)) :
    (perform key g ω a h v st note).2.record = st.record ∧ (st.void → (perform key g ω a h v st note).2.void) := by
  unfold perform
  split
  · exact hn _ _ _
  · exact ⟨rfl, id⟩
theorem party_keeps {δ : Type} (x : Option δ) (fits room) (st : State c) {f} (h : f.2.record = st.record ∧ (st.void → f.2.void)) :
    (ofParty x fits room st f).2.record = st.record ∧ (st.void → (ofParty x fits room st f).2.void) := by
  unfold ofParty
  split <;> (try split_ifs) <;> first | exact h | exact ⟨rfl, id⟩
/-- All requests but moves of the model are answered at once, and keep the record. -/
theorem host_pure (key g) {q : Query c} (no : ∀ mv h, q ≠ .inl ⟨.model mv, h⟩) (st : State c) :
    ∃ y, host key g ω q st = pure y ∧ y.2.record = st.record ∧ (st.void → y.2.void) := by
  rcases q with ⟨a, ha⟩ | z
  swap; · exact ⟨_, rfl, rfl, id⟩
  cases a with
  | model mv => exact absurd rfl (no mv ha)
  | start j r t => exact ⟨_, rfl, by split_ifs; exacts [⟨rfl, id⟩, perform_keeps _ _ _ _ _ _ fun _ _ _ => ⟨rfl, .inl⟩]⟩
  | enrol i r => exact ⟨_, rfl, by split; exacts [⟨rfl, id⟩, perform_keeps _ _ _ _ _ _ fun _ _ _ => ⟨rfl, .inl⟩]⟩
  | round1 i r msg b => exact ⟨_, rfl, party_keeps _ _ _ _ (perform_keeps _ _ _ _ _ _ fun _ _ _ => by split <;> exact ⟨rfl, id⟩)⟩
  | _ => exact ⟨_, rfl, party_keeps _ _ _ _ (perform_keeps _ _ _ _ _ _ fun _ _ _ => ⟨rfl, id⟩)⟩

/-- The host of the code's game with its table. -/
def left (D : Lot c) (ω : Table c.p lock) (q : Query c) (u : State c × Cooked c) : Pg (q.Reply × State c × Cooked c) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (host D.key D.g ω q u.1).serve keepCooked u.2
/-- The two sides agree. -/
def Both (D : Lot c) (ω : Table c.p lock) (u : State c × Cooked c) (v : Notes c × Back c) (t : Trace c) : Prop :=
  Mirror D ω v.1 t v.2 ∧ Coded D ω v.1 u.1 v.2 ∧ u.1.record.batches = [] ∧ ∀ y tag, u.2 (.coin (.inr y, tag)) = v.2.T (.coin (.inr y, tag))
theorem left_void {q u} (h : u.1.void) : ∀ r ∈ (lawOf (left D ω q u)).support, r.2.1.void := by
  by_cases m : ∃ mv h, q = .inl ⟨.model mv, h⟩
  · obtain ⟨mv, hq, rfl⟩ := m
    intro r hr
    simp only [left, host, serve_map, Functor.map_map, lawOf, Env.law_map, PMF.mem_support_map_iff] at hr
    obtain ⟨_, -, rfl⟩ := hr
    exact h
  · obtain ⟨y, e, -, v⟩ := host_pure (ω := ω) D.key D.g (fun mv h e => m ⟨mv, h, e⟩) u.1
    intro r hr
    rw [left, e] at hr
    obtain rfl := mem_pure (b := (y.1, y.2, u.2)) hr
    exact v h
theorem step_key {mv hq} (k : Notes c) (B : Back c) (t : Trace c) : under D.u (step ω D.zero (.inl ⟨.model mv, hq⟩) (k, B) t) =
    (fun y => ((y.1.1.1, afterKey k mv.1 y.1.1.1, ⟨y.1.1.2, y.1.2, B.C⟩), { y.2 with
      named := y.2.named ++ (afterKey k mv.1 y.1.1.1).strange.drop k.strange.length, bad := y.2.bad ∨ 2 ^ 511 ≤ (afterKey k mv.1 y.1.1.1).strange.length })) <$>
      under D.u (serveT (cached .none) (answer H GyreHelped.expand slots (tableOf ω B.C) mv.1 B.s) B.T t) := by
  have e : back ω .none mv.1 B = (do
      let y ← serveT (cached .none) (answer H GyreHelped.expand slots (tableOf ω B.C) mv.1 B.s) B.T
      pure (y.1.1, ⟨y.1.2, y.2, B.C⟩)) := by
    obtain ⟨mv, f⟩ := mv
    cases mv <;> first | rfl | exact f.elim
  refine Eq.trans (congrArg (under D.u) ?_) (via_map _ _ _)
  unfold step
  dsimp only
  rw [served_key, e]
  generalize serveT (cached .none) (answer H GyreHelped.expand slots (tableOf ω B.C) mv.1 B.s) B.T = X
  show ((X t >>= _) >>= _) >>= _ = X t >>= _
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]; rfl
theorem one_step (steps : ∀ q, (∀ mv h, q ≠ .inl ⟨.model mv, h⟩) → Step D q) (S : D.Sound) (q u v t) (b : Both D ω u v t) :
    Sim (fun r r' => r.2.1.void ∨ r'.2.bad ∨ r'.2.twice ∨ (r.1 = r'.1.1 ∧ Both D ω r.2 r'.1.2 r'.2)) (left D ω q u) (under D.u (step ω D.zero q v t)) := by
  obtain ⟨st, U⟩ := u
  obtain ⟨k, B⟩ := v
  obtain ⟨M, X, nil, co⟩ := b
  by_cases m : ∃ mv h, q = .inl ⟨.model mv, h⟩
  · obtain ⟨mv, hq, rfl⟩ := m
    have near : Sim (fun r r' => r.1 = r'.1.1 ∧ KeyPart r.2.1.record r'.1.2.2.s ∧ r.2.1 = { st with record := r.2.1.record } ∧ r.2.1.record.batches = [] ∧
        ∀ y tag, r.2.2 (.coin (.inr y, tag)) = r'.1.2.2.T (.coin (.inr y, tag))) (left D ω (.inl ⟨.model mv, hq⟩) (st, U))
        (under D.u (step ω D.zero (.inl ⟨.model mv, hq⟩) (k, B) t)) := by
      have e : answer (Q := W.Q) (R := W.R) H GyreHelped.expand slots ω mv.1 st.record = answer H GyreHelped.expand slots (tableOf ω B.C) mv.1 st.record :=
        Same.answer ⟨keyAgree_base, fun n x _ _ h => by rw [show st.record.batches = [] from nil] at h; cases h⟩ _
      rw [step_key, left]
      simp only [host]
      rw [e]
      rcases twin_answer (ω := tableOf ω B.C) (hq mv rfl) X.keys with ⟨a, a', e1, e2, r⟩ | ⟨y, tag, f, f', e1, e2, r⟩ <;> rw [e1, e2]
      · exact Sim.pure ⟨r.1, r.2.1, rfl, r.2.2.1.trans nil, co⟩
      · have c₀ := co y tag
        dsimp only at c₀
        rcases h : B.T (.coin (.inr y, tag)) with _ | w <;> rw [h] at c₀
        · have l : ((f <$> ask (.coin (.inr y, tag)) : Host c _) ).serve keepCooked U =
              sample (unif (Ext Fq)) >>= fun v => pure (f v, update U (.coin (.inr y, tag)) (some v)) := by
            show keepCooked (.inr (.coin (.inr y, tag))) U >>= _ = _
            simp only [keeps, c₀]; rfl
          have l' : under D.u (serveT (cached .none) (f' <$> ask (.coin (.inr y, tag)) : Host c _) B.T t) =
              sample (unif (Ext Fq)) >>= fun v => pure ((f' v, update B.T (.coin (.inr y, tag)) (some v)), t) := by
            show under D.u ((cached .none (.inr (.coin (.inr y, tag))) B.T >>= _) t) = _
            simp only [cached, h]; rfl
          rw [serve_map, l, l']
          refine Sim.same (sample (unif (Ext Fq))) fun v => Sim.pure ⟨(r v).1, (r v).2.1, rfl, (r v).2.2.1.trans nil, fun y' tag' => ?_⟩
          by_cases e : (Oracle.coin (.inr y', tag') : Oracle c.p lock) = .coin (.inr y, tag)
          · cases e; simp only [update_self]
          · simp only [update_of_ne e]; exact co y' tag'
        · have l : ((f <$> ask (.coin (.inr y, tag)) : Host c _) ).serve keepCooked U = pure (f w, U) := by
            show keepCooked (.inr (.coin (.inr y, tag))) U >>= _ = _
            simp only [keeps, c₀]; rfl
          have l' : under D.u (serveT (cached .none) (f' <$> ask (.coin (.inr y, tag)) : Host c _) B.T t) = pure ((f' w, B.T), t) := by
            show under D.u ((cached .none (.inr (.coin (.inr y, tag))) B.T >>= _) t) = _
            simp only [cached, h]; rfl
          rw [serve_map, l, l']
          exact Sim.pure ⟨(r w).1, (r w).2.1, rfl, (r w).2.2.1.trans nil, co⟩
    refine fun F F' h1 hF => near F (fun b => if b ∈ (lawOf (under D.u (step ω D.zero (.inl ⟨.model mv, hq⟩) (k, B) t))).support then F' b else ⊤) h1
      (fun a b r => ?_) |>.trans ?_
    · split_ifs with hb
      swap; · exact le_top
      refine hF a b ?_
      by_cases nb : b.2.bad
      · exact .inr (.inl nb)
      obtain ⟨M', X'⟩ := key_step (v := b.1.1) (k' := b.1.2.1) (B' := b.1.2.2) M (runs_of hb) nb
      exact .inr (.inr (.inr ⟨r.1, M', r.2.2.1 ▸ X' st _ X r.2.1, r.2.2.2⟩))
    · rw [mean_congr _ fun b hb => if_pos hb]
  · have no mv h e := m ⟨mv, h, e⟩
    obtain ⟨y, e, rc, -⟩ := host_pure (ω := ω) D.key D.g no st
    rw [left, e]
    refine sim_support fun a ha b hb => ?_
    obtain rfl := mem_pure (b := (y.1, y.2, U)) ha
    have g : Go D.u true (step ω D.zero q (k, B)) t (b.1.1, b.1.2.1, b.1.2.2) b.2 := runs_of hb
    by_cases nb : b.2.bad
    · exact .inr (.inl nb)
    by_cases nt : b.2.twice
    · exact .inr (.inr (.inl nt))
    obtain ⟨M', X'⟩ := steps q no _ _ _ _ _ _ _ _ _ M g nb
    obtain ⟨_, _, -, g', -⟩ := go_step g
    exact (X' rfl S nt st y X e).imp_right fun ⟨e1, X''⟩ => .inr (.inr ⟨e1, M', X'', rc ▸ nil, fun z tag => (co z tag).trans (served_calm _ _ no g' z tag).symm⟩)
theorem code_whole (steps : ∀ q, (∀ mv h, q ≠ .inl ⟨.model mv, h⟩) → Step D q) (S : D.Sound) (p : Prog (Query c) Query.Reply α) {u v t}
    (b : u.1.void ∨ t.bad ∨ t.twice ∨ Both D ω u v t) :
    Sim (fun r r' => r.2.1.void ∨ r'.2.bad ∨ r'.2.twice ∨ (r.1 = r'.1.1 ∧ Both D ω r.2 r'.1.2 r'.2)) (p.serve (left D ω) u)
      (under D.u (serveT (step ω D.zero) p v t)) := by
  have lost (p p' : Prog (Query c) Query.Reply α) (u v t) (b : u.1.void ∨ t.bad ∨ t.twice) :
      Sim (fun r r' => r.2.1.void ∨ r'.2.bad ∨ r'.2.twice ∨ (r.1 = r'.1.1 ∧ Both D ω r.2 r'.1.2 r'.2)) (p.serve (left D ω) u)
        (under D.u (serveT (step ω D.zero) p' v t)) := sim_support fun a ha r hr => by
    have gr : Grows t r.2 := steady_grows.serve (fun q st => steady_grows.step ω D.zero q st) p' v t r.1 r.2 (runs_of hr)
    rcases b with b | b | b
    · exact .inl (lawWith_inv (h := fun x s => lawOf (left D ω x s)) (Inv := fun s => s.1.void) (fun _ _ h => left_void h) p b a (lawOf_serve _ p u ▸ ha))
    · exact .inr (.inl (gr.bad b))
    · exact .inr (.inr (.inl (gr.twice b)))
  induction p generalizing u v t with
  | ret a => exact Sim.pure (b.imp_right (Or.imp_right (Or.imp_right fun b => ⟨rfl, b⟩)))
  | draw l k ih => exact Sim.same (sample l) fun x => ih x b
  | ask x k ih =>
    rcases b with b | b | b | b
    iterate 3 exact lost _ _ _ _ _ (by simp [b])
    refine Sim.congr_right (under_bind' _ (step ω D.zero x v t) fun r => serveT (step ω D.zero) (k r.1.1) r.1.2 r.2) ((one_step steps S x u v t b).bind fun r r' e => ?_)
    rcases e with e | e | e | ⟨e, b⟩
    iterate 3 exact lost _ _ _ _ _ (by simp [e])
    have := ih r.1 (.inr (.inr (.inr b))); rwa [e] at this ⊢

/-! ## The end -/
variable {k : Notes c} {B : Back c} {t : Trace c} {st : State c}
theorem mirror_empty : Mirror D ω .empty .empty .empty := by
  refine ⟨⟨apart_empty, ⟨fun _ h => (by cases h), by simp [Notes.empty]⟩, fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ _ _ h => (by cases h),
    by simp [Notes.empty], fun _ _ h => (by cases h)⟩, solid_empty, fun _ h => (by cases h), ⟨rfl, rfl⟩, fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun C _ => ⟨.refl, ?_, ?_, ?_⟩⟩
  · exact ⟨fun _ _ h => (by cases h), fun _ _ _ => by simp [Back.empty, State.empty, Engine.State.empty, Notes.empty, Book.empty]⟩
  · exact ⟨by simp [Notes.empty, Book.empty], fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ h => (by cases h),
      fun _ _ _ _ h => (by cases h)⟩
  · exact ⟨fun _ _ _ h => (by cases h), fun _ _ => by simp [Back.empty, Engine.State.empty, Notes.empty, Book.empty], fun _ _ _ _ h => (by cases h),
      fun _ _ _ h => (by cases h)⟩
theorem coded_empty : Coded D ω .empty ⟨.empty, ⟨fun _ => none, fun _ _ => none⟩, 0, 0, [], [], False, False⟩ .empty :=
  ⟨⟨id, id⟩, ⟨⟨rfl, rfl, rfl⟩, fun _ _ _ => .rfl⟩, ⟨rfl, rfl⟩, fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h),
    ⟨fun _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩,
    ⟨fun _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩,
    fun _ _ => ⟨fun _ _ h => (by cases h), fun _ _ => rfl, fun _ _ _ h => (by cases h), fun _ _ _ => rfl⟩⟩
/-- Round 1 is answered on live lanes alone. -/
theorem msg_pub {s : Rec c} (h : Reach ω s) : ∀ a j, (s.msg1 a j).isSome → ∃ d, a.pub = some (false, d) := by
  induction h with
  | refl => intro a j h; simp [Engine.State.empty] at h
  | @tail s _ _ hn hs =>
    obtain ⟨mv, r, hr⟩ := hn
    refine Leaves.of_possible (P := fun y : mv.Reply × Rec c => ∀ a j, (y.2.msg1 a j).isSome → ∃ d, a.pub = some (false, d)) ?_ hr
    have keep : ∀ {α : Type} {p : Act c.p lock Empty (fun _ => Unit) (α × Rec c)}, Leaves (fun y => y.2.msg1 = s.msg1) p →
        Leaves (fun y => ∀ a j, (y.2.msg1 a j).isSome → ∃ d, a.pub = some (false, d)) p := fun h => leaves_mono h fun y hy => hy ▸ hs
    cases mv with
    | round1 a j msg =>
      simp only [answer, answerWith]
      split
      · rename_i d _ hd
        split
        · refine leaves_bind_all _ fun _ => leaves_bind_all _ fun _ a' j' h => ?_
          by_cases ha : a' = a
          · exact ha ▸ ⟨d, hd⟩
          · exact hs a' j' (by simpa [update_of_ne ha] using h)
        · exact hs
      · exact hs
    | deal n _ | take n _ _ | send n | shown n _ | echo n | pass n | lists n _ | sealed n _ | toss n =>
      refine keep ?_; simp only [answer, answerWith]; exact leaves_mono (take_rounds _ _ _ ω _ n s) fun _ h => h.1
    | _ =>
      refine keep ?_
      simp only [answer, answerWith]
      repeat' (first
        | exact rfl
        | refine leaves_map _ (leaves_all _ fun _ => ?_)
        | refine leaves_bind_all _ fun _ => ?_
        | split
        | (show (_ : _ × Rec c).2.msg1 = _; split))
/-- A message that the record counts as signed is signed by the crate's logs. -/
theorem signed_of (M : Mirror D ω k t B) (X : Coded D ω k st B) {r m} (h : B.s.Signed r m) : st.Signed r m := by
  obtain ⟨a, rfl, ⟨j₀, h₀⟩, all⟩ := h
  have G := M.good _ (.refl _)
  obtain ⟨n, S, nm, -⟩ := X.logs.answered a j₀ m (all j₀ h₀)
  obtain ⟨-, tk⟩ := G.reach.basic.sent a j₀ (by rw [all j₀ h₀]; rfl)
  obtain ⟨d, pub⟩ := msg_pub G.reach a j₀ (by rw [all j₀ h₀]; rfl)
  obtain ⟨w, tk⟩ := Option.isSome_iff_exists.1 tk
  obtain ⟨n', S', nm', mem⟩ := X.logs.taken j₀ a w d tk pub (let ⟨_, _, _, _, _, g⟩ := nm; g)
  refine ⟨_, mem, rfl, fun j hj m' => ?_⟩
  obtain ⟨j', hj', e⟩ := List.mem_map.1 m'
  obtain rfl : j' = j := Fin.ext e
  have : j' ∈ a.1.req.signers := by obtain ⟨y, -, f, e, -⟩ := nm'; rw [← e, ← f.signers.1]; exact List.mem_toFinset.2 hj'
  obtain ⟨n'', S'', nm'', ans⟩ := X.logs.answered a j' m (all j' (mem_sdiff.2 ⟨this, hj⟩))
  exact (nm''.unique G.labels nm').1 ▸ ans
/-- The record counts no more lanes than the crate's logs. -/
theorem lanes_le (M : Mirror D ω k t B) (X : Coded D ω k st B) (r) : (B.s.lanes r).length ≤ #(st.lanes r) := by
  have G := M.good _ (.refl _)
  have mem {a} (h : a ∈ B.s.lanes r) : a.1.rid.run = r ∧ a.2.1 ∈ a.1.req.groups ∧ (∃ d, a.pub = some (false, d)) ∧ ∃ i nm, B.s.took a i = some nm := by
    simp only [Engine.State.lanes, List.mem_flatMap, List.mem_filter, List.mem_reverse, List.mem_dedup, List.mem_map, decide_eq_true_eq] at h
    obtain ⟨lab, ⟨⟨⟨i, lab', nm⟩, h1, rfl⟩, h2⟩, g, h3, l, ⟨-, h4⟩, rfl⟩ := h
    obtain ⟨⟨_, d⟩, h5, rfl⟩ := Option.map_eq_some_iff.1 h4
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun y => y.1 = i ∧ y.2.1 = lab').2 ⟨_, h1, by simp⟩)
    exact ⟨h2, h3, ⟨d, h5⟩, i, y.2.2, Option.map_eq_some_iff.2 ⟨y, hy, rfl⟩⟩
  have one (a) (h : a ∈ B.s.lanes r) : ∃ n, (∃ S, NameOf D k a n S) ∧ n ∈ st.lanes r := by
    obtain ⟨rfl, h2, ⟨d, h3⟩, i, nm, h4⟩ := mem h
    obtain ⟨n, S, g1, g2⟩ := X.logs.taken i a nm d h4 h3 h2
    exact ⟨n, ⟨S, g1⟩, List.mem_toFinset.2 (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨g2, by simp⟩, rfl⟩)⟩
  choose! f hf using one
  have nd : (B.s.lanes r).Nodup := by
    unfold Engine.State.lanes
    refine List.nodup_flatMap.2 ⟨fun lab hl => List.nodup_flatMap.2 ⟨fun g _ => ((List.nodup_finRange _).filter _).map fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).2,
      List.Pairwise.imp (fun ne => List.disjoint_left.2 fun x h1 h2 => ?_) (?_ : lab.req.groups.Nodup)⟩,
      List.Pairwise.imp (fun ne => List.disjoint_left.2 fun x h1 h2 => ?_) ((List.nodup_reverse.2 (List.nodup_dedup _)).filter _)⟩
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h1
      obtain ⟨_, -, e⟩ := List.mem_map.1 h2
      exact ne (Prod.mk.inj (Prod.mk.inj e).2).1.symm
    · simp only [List.mem_filter, List.mem_reverse, List.mem_dedup, List.mem_map] at hl
      obtain ⟨⟨⟨i, _, nm⟩, h1, rfl⟩, -⟩ := hl
      obtain ⟨l, h2⟩ := G.signers.takes _ _ _ h1
      obtain ⟨y, h3, rfl, -⟩ := G.signers.taken _ _ _ _ h2
      obtain ⟨S, f⟩ := (G.labels.formed y h3.1).1
      exact f.signers.2.2.2.2.1
    · obtain ⟨_, -, h1⟩ := List.mem_flatMap.1 h1
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 h1
      obtain ⟨_, -, h2⟩ := List.mem_flatMap.1 h2
      obtain ⟨_, -, e⟩ := List.mem_map.1 h2
      exact ne (Prod.mk.inj e).1.symm
  rw [← List.toFinset_card_of_nodup nd]
  refine card_le_card_of_injOn f (fun a ha => (hf a (List.mem_toFinset.1 ha)).2) fun a ha b hb e => ?_
  obtain ⟨_, y, h1, h2, h3, h4, h5⟩ := (hf a (List.mem_toFinset.1 ha)).1
  obtain ⟨_, y', h1', h2', h3', h4', h5'⟩ := (hf b (List.mem_toFinset.1 hb)).1
  rw [h4, h4'] at e
  obtain ⟨e1, e2, e3⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using e
  have z := M.numbered.apart.dig_inj (G.labels.formed y h1.1).2 (G.labels.formed y' h1'.1).2 (congrArg ofFn e1)
  obtain rfl : y = y' := List.inj_on_of_nodup_map G.labels.nodup h1.1 h1'.1 (Prod.mk.inj z).2
  have small {y : Spoken c} {S g} (f : Formed D k y S) (m : g ∈ y.2.req.groups) : g < 2 ^ 32 := by
    obtain ⟨q, _, _, -, -, -, -, -, -, e, -⟩ := f
    rw [e] at m
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 m
    exact value_lt x
  have lane (l : Fin c.k) : l.val < 2 ^ 32 := by have := l.2; have := c.valid.2.1; have := c.valid.2.2.1; omega
  have v2 := congrArg Fin.val e2
  have v3 := congrArg Fin.val e3
  rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (small h2 (h3 ▸ h5)), Nat.mod_eq_of_lt (small h2 (h3' ▸ h5'))] at v2
  rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (lane _), Nat.mod_eq_of_lt (lane _)] at v3
  exact Prod.ext (h3.symm.trans h3') (Prod.ext v2 (Fin.ext v3))
theorem codeMid_of (steps : ∀ [Wide] c (D : Lot c) q, (∀ mv h, q ≠ .inl ⟨.model mv, h⟩) → Step D q) : CodeMid := by
  intro _ c named count n B γ
  let D := lotOf named γ
  unfold game mid
  rw [under_bind']
  refine Sim.same (sample (tables c.p lock)) fun ω => ?_
  have run := code_whole (ω := ω) (steps c D) lot_sound B (u := (⟨.empty, ⟨fun _ => none, fun _ _ => none⟩, 0, 0, [], [], False, False⟩, fun _ => none))
    (v := (.empty, .empty)) (t := .empty) (.inr (.inr (.inr ⟨mirror_empty, coded_empty, rfl, fun _ _ => rfl⟩)))
  rw [← lot_g (named := named)]
  erw [aside_serve (Z := W.Q) (V := W.R) Oracle.law (host D.key D.g ω), bind_map_left, under_bind']
  refine Sim.bind run ?_
  rintro ⟨⟨r, m, sig⟩, st, U⟩ ⟨⟨out, k, bk⟩, t⟩ h
  refine Sim.pure ?_
  rintro ⟨nv, win⟩
  rcases h with h | h | h | ⟨rfl, M, X, -⟩
  · exact absurd h nv
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  obtain ⟨⟨pub, hp, w⟩, h2, h3, h4, h5⟩ := win.resolve_left X.live.1
  obtain ⟨e1, e2, -⟩ := X.keys.same
  dsimp only at e1 e2 h2 h3 h4 h5 hp w
  have ek : keyOf GyreHelped.expand ω bk.s r = keyOf GyreHelped.expand ω st.record r := by
    unfold keyOf batch1Out Engine.State.keyProc; rw [e1]
  refine .inl ⟨?_, e2 ▸ h2, fun s => h3 (signed_of M X s), e2 ▸ h4, fun r' hr => (lanes_le M X r').trans (h5 r' (e2 ▸ hr))⟩
  dsimp only
  rw [ek]
  exact accepts_of hp w
end Refine.GyreHelpedBatch.Play.Hashed
