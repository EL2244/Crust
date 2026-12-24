import Block.Late.Witness.Engine
import Block.Late.Proof.Joined.Lazy
/-! # On the engine, an honest run signs under the notes of late approval

The relay is that of `Joined/Witness/Path`, with two honest parties, and it reads no note. The chance is shown to be positive along the path of that
file, on which the key, the matrix and the nonce are 0, the hash is constant and the test accepts. -/
noncomputable section
namespace Block.Late.Witness.Signs
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Block.Joined Block.Joined.Path
open MoulinBlock.Engine (After Crs)
open IdealSigner (Oracle)
open MoulinTracked.Signer (row)
open Block.Witness (caps Relay table mem_then mem_true mem_pure mem_of_eq mem_lazy mem_unif)
open Block.Witness.Stops (stopping Missing)
set_option linter.unusedSectionVars false
variable [Params] {α β : Type}

/-- The game of `Late.Joined` with the goal `win`. -/
def judged (win : Goal (Block.scheme caps) α) : After (face caps pair ∅ 2) α :=
  let K := Joined.later caps (after caps pair ∅ 2).answer
  ⟨K.σ, K.Z, K.V, K.ν, K.init, K.answer, K.enter, fun a w => (decide ·) <$> win a w.1.1⟩
/-- The coordinator notes a valid signature, and it is built from the four rounds of the signers. -/
def signed : Goal (Block.scheme caps) (Session τ × Request τ) := fun x g => do
  pure ((← g.log.signed x.1 x.2) ∧ Witness.Built g.log id g.state (Witness.shown g.shared.2 g.log.Corrupt x.2.msg) 0 x.1 x.2)
def Signed : Prop := ∀ msg, 0 < ((judged signed).real (rules 4)).chance fun _ => Prod.fst <$> (Path.relay msg).serve (admit caps) 0
omit [Params] in
/-- **The joined protocol signs under late notes**, at both parameter sets. -/
def Delivers : Prop := @Signed .small ∧ @Signed .large

attribute [local irreducible] Prog.Same handed MoulinBlock.Engine.crs
/-! ## The two logs -/
inductive Alike : Event (Block.scheme caps) → Event (Block.scheme caps) → Prop
  | step (i n x o) {l l'} : (∀ σ, .signature σ ∈ l' ↔ .signature σ ∈ l) → Alike (.step i n x o l) (.step i n x o l')
  | corrupt (i) : Alike (.corrupt i) (.corrupt i)
def Near (c c' : Config (Block.scheme caps)) : Prop := List.Forall₂ Alike c.log.events c'.log.events ∧ c'.state = c.state ∧ c'.shared = c.shared
theorem left {A B : Type} {R : A → B → Prop} {l l'} (h : List.Forall₂ R l l') {a} (m : a ∈ l) : ∃ b ∈ l', R a b := by
  induction h with
  | nil => cases m
  | cons r _ ih => exact (List.mem_cons.1 m).elim (fun e => ⟨_, List.mem_cons_self, e ▸ r⟩) fun m => (ih m).imp fun _ => .imp_left (List.mem_cons_of_mem _)
variable {c c' : Config (Block.scheme caps)}
theorem Near.twin (h : Near c c') : c'.log.Corrupt = c.log.Corrupt ∧ c'.log.Started = c.log.Started := by
  constructor
  · funext i
    exact propext ⟨fun m => by obtain ⟨_, m, ⟨⟩⟩ := left h.1.flip m; exact m, fun m => by obtain ⟨_, m, ⟨⟩⟩ := left h.1 m; exact m⟩
  · funext i n t
    refine propext ⟨fun ⟨_, _, m⟩ => ?_, fun ⟨_, _, m⟩ => by obtain ⟨_, m, ⟨⟩⟩ := left h.1 m; exact ⟨_, _, m⟩⟩
    obtain ⟨_, m, ⟨⟩⟩ := left h.1.flip m
    exact ⟨_, _, m⟩
def Blind {α : Type} : Relay α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Blind (k b)
  | .ask (.step ..) k => (∀ o l l', k (some (o, l)) = k (some (o, l'))) ∧ ∀ r, Blind (k r)
  | .ask (.oracle _) k | .ask (.corrupt _) k | .ask (.ideal ..) k => ∀ r, Blind (k r)
theorem Blind.bind {p : Relay α} {f : α → Relay β} (h : Blind p) (hf : ∀ a, Blind (f a)) : Blind (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    cases x with
    | step i n y => exact ⟨fun o l l' => congrArg (Prog.bind · f) (h.1 o l l'), fun r => ih r (h.2 r)⟩
    | _ => exact fun r => ih r (h r)
theorem Blind.stopping {p : Relay α} (h : Blind p) : Blind (stopping p) := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    cases x with
    | step i n y => exact ⟨fun o l l' => by simp only [Missing, reduceCtorEq, if_false, h.1 o l l'], fun r => by
        dsimp only; split_ifs; exacts [trivial, ih r (h.2 r)]⟩
    | _ => exact fun r => by dsimp only; split_ifs; exacts [trivial, ih r (h r)]
theorem blind_sign (key k a pub msg) : Blind (Path.sign key k a pub msg) := by
  have g (i n x) : Blind (go i n x) := ⟨fun _ _ _ => rfl, fun _ => trivial⟩
  have l (y) : Blind (Block.Witness.look y) := fun _ => trivial
  have r (n x p) : Blind (Path.round n x p) := .bind (g ..) fun _ => .bind (g ..) fun _ => .bind (l _) fun _ => trivial
  exact .bind (r ..) fun _ => .bind (.bind (g ..) fun _ => .bind (g ..) fun _ => .bind (l _) fun _ => .bind (l _) fun _ => .bind (g ..) fun _ =>
    .bind (g ..) fun _ => trivial) fun _ => .bind (.bind (g ..) fun _ => .bind (g ..) fun _ => trivial) fun _ => .bind (r ..) fun _ => .bind (r ..) fun _ =>
    .bind (r ..) fun _ => .bind (r ..) fun _ => .bind (g ..) fun _ => .bind (g ..) fun _ => trivial
theorem lift {live} {p : Relay α} (b : Blind p) : ∀ {c c'}, Near c c' → ∀ r ∈ (fixed table (p.serve (gate caps live (Block.model caps).answer) c)).support,
    ∃ d, (r.1, d) ∈ (fixed table (p.serve (gate caps live (Joined.answer caps)) c')).support ∧ Near r.2 d := by
  induction p with
  | ret a => intro c c' h r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨c', mem_pure _, h⟩
  | draw d k ih =>
    intro c c' h r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨w', m, h'⟩ := ih y (b y) h r hr
    exact ⟨w', (PMF.mem_support_bind_iff ..).2 ⟨y, hy, m⟩, h'⟩
  | ask x k ih =>
    intro c c' h r hr
    rw [show fixed table ((Prog.ask x k).serve _ c) = _ from Middle.fixed_bind' table (gate caps live (Block.model caps).answer x c) _] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    suffices ∃ y' ∈ (fixed table (gate caps live (Joined.answer caps) x c')).support, k y'.1 = k y.1 ∧ Blind (k y.1) ∧ Near y.2 y'.2 by
      obtain ⟨y', m, e, bl, h'⟩ := this
      obtain ⟨d, m', h''⟩ := ih y.1 bl h' r hr
      exact ⟨d, mem_then y' m (by rw [e]; exact m'), h''⟩
    have bl : Blind (k y.1) := by cases x; exacts [b _, b.2 _, b _, b _]
    by_cases ho : Open caps live x
    swap
    · obtain ⟨a, e⟩ := Path.gate_shut ho
      rw [e] at hy ⊢; cases (PMF.mem_support_pure_iff ..).1 hy
      exact ⟨_, mem_pure _, rfl, bl, h⟩
    rw [Path.gate_open ho] at hy ⊢
    obtain ⟨w', _, _⟩ := c'
    obtain ⟨t₁, t₂⟩ := h.twin
    obtain ⟨ev, rfl, rfl⟩ := h
    dsimp only at t₁ t₂
    rcases x with z | ⟨i, n, x⟩ | i | ⟨a, z⟩
    · cases (PMF.mem_support_pure_iff ..).1 hy; exact ⟨_, mem_pure _, rfl, bl, ev, rfl, rfl⟩
    · rw [Joined.answer_step, step_eq, fixed_map']
      rw [step_eq] at hy
      have e : (¬ w'.Corrupt i ∧ (Block.model caps).allows w' i n x ∧ (x.isLeft → ∀ t, ¬ w'.Started i n t)) ↔
          ¬ c.log.Corrupt i ∧ (Block.model caps).allows c.log i n x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i n t) := by
        simp only [Block.model, capped, t₁, t₂]
      by_cases q : ¬ c.log.Corrupt i ∧ (Block.model caps).allows c.log i n x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i n t)
      · rw [if_pos q] at hy
        rw [if_pos (e.2 q), t₁]
        obtain ⟨u, hu, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
        erw [fixed_map'] at hy
        obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
        refine ⟨_, (PMF.mem_support_map_iff ..).2 ⟨(some v.1.1, ⟨w'.add (.step i n x v.1.1.1 v.1.1.2), _, v.2⟩), (PMF.mem_support_bind_iff ..).2 ⟨u, hu, by
          erw [fixed_map']; exact (PMF.mem_support_map_iff ..).2 ⟨v, hv, rfl⟩⟩, rfl⟩, b.1 .., bl, .cons (.step _ _ _ _ fun _ => by simp [notes]) ev, rfl, rfl⟩
      · rw [if_neg q] at hy
        rw [if_neg (mt e.1 q)]
        cases (PMF.mem_support_pure_iff ..).1 hy
        exact ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, mem_pure _, rfl⟩, rfl, bl, ev, rfl, rfl⟩
    · simp only [Joined.answer, Model.answer, Block.model, capped, Model.static, false_and, if_false] at hy ⊢
      cases (PMF.mem_support_pure_iff ..).1 hy; exact ⟨_, mem_pure _, rfl, bl, ev, rfl, rfl⟩
    · simp only [Joined.answer, Model.answer, t₁] at hy ⊢
      split_ifs at hy ⊢
      · rw [fixed_map'] at hy ⊢
        obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
        exact ⟨_, (PMF.mem_support_map_iff ..).2 ⟨v, hv, rfl⟩, rfl, bl, ev, rfl, rfl⟩
      · cases (PMF.mem_support_pure_iff ..).1 hy; exact ⟨_, mem_pure _, rfl, bl, ev, rfl, rfl⟩

/-! ## The late game as a host -/
abbrev K := Joined.later caps (after caps pair ∅ 2).answer
def real (s : Crs (pair.setup ∅ 2)) (y : Play caps pair ∅ 2) (t : Under caps pair ∅ 2) : Prog Oracle Oracle.Answer (y.Reply × Under caps pair ∅ 2) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$>
    (ofCoins (MoulinBlock.Engine.answer (rules 4) s (MoulinBlock.Engine.real (rules 4) s) y t.1)).serve K.around t.2
def ruled (x : Play caps pair ∅ 2) (u : ℕ × Under caps pair ∅ 2) : Prog Oracle Oracle.Answer (x.Reply × ℕ × Under caps pair ∅ 2) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (admit caps x u.1).serve (real str) u.2
attribute [local irreducible] MoulinBlock.Engine.answer MoulinBlock.Engine.real layout in
theorem real_same {y} (hy : onPlay y = false) (t) : (real str y t).Same (Path.real str 4 y t) := by
  have := real_calls (ρ := rules 4) (F := face caps pair ∅ 2) (c := fun | .inl x => signing x | _ => false) (d := onPlay)
    (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (fun x h => by cases x; exacts [h, rfl]) str y hy t.1
  unfold MoulinUnaided.Joined.Cnt at this
  refine Prog.Same.map (same_off (fun x w hx => ?_) this _) _
  rcases x with (x | x) | _ | _
  · exact ((gate_same hx w.1.2 w.1.1).map _).trans (.of_eq (Functor.map_map (fun r : _ × Config (Block.scheme caps) => (r.1, r.2, w.1.2))
      (fun r => (r.1, r.2, w.2)) _).symm)
  all_goals exact .refl _
theorem off {p : Player α} (hp : Law.Calls onPlay p 0) (t) : fixed table (p.serve ruled t) = fixed table (p.serve (Path.ruled str 4) t) :=
  Prog.Same.fixed_eq (same_off (c := onPlay) (fun x u hx => Prog.Same.map (same_off (c := onPlay) (fun y t hy => real_same hy t)
    (by simpa [hx] using admit_off x u.1) _) _) hp t) _
theorem serve_move {p : Relay α} (hp : p.Calls isCoin 0) (m w live coins) (g : Config (Block.scheme caps)) :
    (p.via move).serve ruled (m, w, (g, live), coins) =
      (fun r => (r.1, m, w, (r.2, live), coins)) <$> p.serve (gate caps live (Joined.answer caps)) g := by
  induction p generalizing g with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b (hp b) g)
  | ask x k ih =>
    have b : (below caps pair ∅ 2 x).serve ruled (m, w, (g, live), coins) =
        (fun r => (some r.1, m, w, (r.2, live), coins)) <$> gate caps live (Joined.answer caps) x g := by
      have : admit caps (.base (.inl x) : Play caps pair ∅ 2) m = (·, m) <$> below caps pair ∅ 2 x := by
        rcases x with _ | _ | _ | ⟨_, (_ | _ | _ | _) | _⟩ <;> first | rfl | exact absurd hp.1 (by simp [isCoin])
      rw [below, serve_call, ruled, this, serve_map, below, serve_call, real, MoulinBlock.Engine.answer,
        if_pos (show (face caps pair ∅ 2).outer (Sum.inl x) from rfl)]
      show _ <$> _ <$> _ <$> ((K.answer (.inl x) _).bind _) = _
      simp only [← bind_pure_comp, Prog.bind_eq]; (repeat erw [Prog.bind_assoc]); rfl
    have e : (move x).serve ruled (m, w, (g, live), coins) =
        (fun r => (r.1, m, w, (r.2, live), coins)) <$> gate caps live (Joined.answer caps) x g := by
      cases x <;> rw [move, serve_map, b, Functor.map_map] <;> rfl
    show (move x >>= fun r => (k r).via move).serve _ _ = _ <$> (gate caps live (Joined.answer caps) x g >>= _)
    rw [serve_seq, e, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1 (by simpa using hp.2 r.1) r.2)
theorem mem_some {γ : Type} {f : γ → Prog Oracle Oracle.Answer Prop} {l : List γ} {y} (m : y ∈ l) (h : True ∈ (fixed table (f y)).support) :
    ∃ ok ∈ (fixed table (l.mapM f)).support, ∃ v ∈ ok, v := by
  induction l with
  | nil => cases m
  | cons a l ih =>
    rw [List.mapM_cons]
    rcases List.mem_cons.1 m with rfl | m
    · obtain ⟨t, ht⟩ := (fixed table (l.mapM f)).support_nonempty
      exact ⟨_, mem_then _ h (mem_then t ht (mem_pure _)), True, List.mem_cons_self, trivial⟩
    · obtain ⟨ok, ho, v, hv, q⟩ := ih m
      obtain ⟨t, ht⟩ := (fixed table (f a)).support_nonempty
      exact ⟨_, mem_then t ht (mem_then ok ho (mem_pure _)), v, List.mem_cons_of_mem _ hv, q⟩
theorem play (win : Goal (Block.scheme caps) α) (B : _ → Player α) : Prog.Same (Q := Oracle) (R := Oracle.Answer)
    (((judged win).real (rules 4)).play B) (Engine.draws MoulinBlock.Engine.crs >>= fun s =>
      (B (((), fun i => if i ∈ (∅ : Finset ℕ) then some .init else none), s)).serve (real s) (start caps pair ∅ 2) >>= fun r =>
        (fun b => b && @decide True (propDecidable _)) <$> (decide ·) <$> win r.1 r.2.2.1.1) :=
  play_any (judged win) _ _ rfl (a := K.around) (funext₂ fun x _ => by cases x <;> rfl)
theorem chance_eq (win : Goal (Block.scheme caps) α) (B) (p) (h : Prog.Same (((judged win).real (rules 4)).play B) p) :
    ((judged win).real (rules 4)).chance B = (lazy Oracle.law p (fun _ => none) true).toReal := chance_real _ _ _ _ h
theorem tag {p : Player α} {t y t'} (f : α → β) (h : (y, t') ∈ (fixed table (p.serve (real str) t)).support) :
    (f y, t') ∈ (fixed table ((f <$> p).serve (real str) t)).support := by
  rw [serve_map, fixed_map']; exact (PMF.mem_support_map_iff ..).2 ⟨_, h, rfl⟩
theorem pos {win : Goal (Block.scheme caps) α} {p : Player α} {r} (hr : r ∈ (fixed table (p.serve ruled (0, start caps pair ∅ 2))).support)
    (w : True ∈ (fixed table (win r.1 r.2.2.2.1.1)).support) :
    0 < ((judged win).real (rules 4)).chance fun _ => Prod.fst <$> p.serve (admit caps) 0 := by
  rw [chance_eq win _ _ (play win _)]
  refine ENNReal.toReal_pos (mem_lazy (g := table) (fun z => by cases z <;> exact mem_unif _)
    (mem_then str ?_ (mem_then (r.1, r.2.2) ?_ ?_)) _ nofun) (PMF.apply_ne_top _ _)
  · erw [fixed_draws]; exact pathString_mem (G := box pair ∅ 2)
  · refine tag (y := (r.1, r.2.1)) Prod.fst ?_
    erw [serve_serve_pair, fixed_map']
    exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩
  · exact (congrArg (_ ∈ PMF.support ·) ((fixed_map' ..).trans (congrArg _ (fixed_map' ..)))).mpr
      ((PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨True, w, rfl⟩, by simp⟩)
theorem signs (hA : Accepts row (2 ^ 41) 0) : Signed := fun msg => by
  obtain ⟨r, hr, w⟩ : ∃ r ∈ (fixed table ((Path.relay msg).serve ruled (0, start caps pair ∅ 2))).support,
      True ∈ (fixed table (signed r.1 r.2.2.2.1.1)).support := by
    obtain ⟨⟨_, t⟩, h₁, key, rfl, o⟩ := leads_opening
    obtain ⟨x, rfl, f, G, X, B, K, Tr, F, ⟨_, m, w, ⟨g, live⟩, coins⟩, h₂, _, rfl, rfl, lv, b, b₁, b₂, b₃, A⟩ := leads_loaded hA msg o
    obtain ⟨_, c, h₃, ⟨j, T⟩, sid, a, pub, W, Z, e, at', tied⟩ := can_sign msg K Tr lv b₁ b₂ b₃ F A (by simp)
    obtain ⟨d, h₄, nr⟩ := lift (blind_sign ..).stopping (c' := g) ⟨List.forall₂_same.2 fun y _ => by
      cases y; exacts [.step _ _ _ _ fun _ => .rfl, .corrupt _], rfl, rfl⟩ _ h₃
    have b {α β : Type} {p : OptionT Player α} {f : α → OptionT Player β} (h : Law.Calls onPlay p.run 0) (h' : ∀ a, Law.Calls onPlay (f a).run 0) :
        Law.Calls onPlay (p >>= f).run 0 := Hop.calls_le (n := 0) (m := 0) h (fun r => by cases r; exacts [trivial, h' _]) le_rfl
    rw [← off (p := opening.run) (b (session_off ..) fun _ => later_off keygen_off)] at h₁
    rw [← off (p := (batched ..).run) (b (session_off ..) fun _ => b ⟨le_rfl, fun _ => trivial⟩ fun _ => b ⟨le_rfl, fun _ => trivial⟩ fun _ => b trivial fun _ => trivial)] at h₂
    refine ⟨((⟨hold x, 0, 6⟩, Path.request (keyOn x) msg (0 : Tn)), m, w, (d, live), coins), ?_, ?_⟩
    · rw [Path.relay, serve_map, fixed_map']
      refine (PMF.mem_support_map_iff ..).2 ⟨(some (keyOn x), m, w, (d, live), coins), ?_, rfl⟩
      erw [serve_seq]; refine mem_then _ h₁ ?_
      erw [serve_seq]; refine mem_then _ h₂ ?_
      erw [serve_seq]; refine mem_then (some (), m, w, (d, live), coins) ?_ (mem_pure _)
      erw [serve_move (stopping_calls (bare_sign ..)), fixed_map']
      exact (PMF.mem_support_map_iff ..).2 ⟨_, h₄, rfl⟩
    · obtain ⟨_, _, _, ev, s⟩ := (T.noted 0 6 _).2 List.mem_cons_self
      obtain ⟨_, ev', ⟨_, _, _, _, iff⟩⟩ := left nr.1 ev
      refine (mem_some (l := d.log.notes 0 6) (y := .signature (Witness.sig0 j)) (List.mem_flatMap.2 ⟨_, ev', by simpa using (iff _).2 s⟩) ?_).elim
        fun ok h => mem_then (∃ v ∈ ok, v) (mem_then ok h.1 (mem_pure _)) (mem_true ⟨h.2, sid, a, pub, W, Z, e, fun y o l σ q u => ?_, ?_⟩)
      · exact mem_of_eq (fixed_verify _ j)
      · obtain ⟨_, q', ⟨_, _, _, _, iff⟩⟩ := left nr.1.flip q
        exact at' _ _ _ σ q' ((iff σ).1 u)
      · rw [nr.twin.1, nr.2.1, nr.2.2, T.corrupt]; exact T.corrupt ▸ tied
  exact pos hr w
omit [Params] in
theorem delivers : Delivers := ⟨@signs .small (@Path.admitted .small).1, @signs .large (@Path.admitted .small).2⟩
end Block.Late.Witness.Signs
