import Block.Joined.Proof.Path.Real
import Block.Witness.Silent
import MoulinUnaided.Proof.Released.PathNever
/-! # Controls of the joined game

A network may make any moves in the engine and after it. If it never hands one honest signer the reply that opens round 4, it never
meets the goal of `Path.Delivers`. At most `Q.blocks` runs of first honest parties open toss 1 of a block, whether or not their
sessions pass. And with a trusted coin the engine's simulator alone, which does not write the coin into toss 1, gets no block taken. -/
noncomputable section
namespace Block.Joined.Path
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open MoulinBlock.Engine (Crs World Tossed Top After Face Rest Digest Echo Mode Mid honest simulator inIdeal)
open IdealSigner (Oracle)
open Block.Witness (caps)
open Block.Witness.Stops (last isSum stray step_calls leaves_marked answer_step answer_other Tied tied coinless step_same)
open MoulinUnaided.Joined (serve_calls via_calls Cnt ofCoins_bind')
open MoulinUnaided.Joined.Late.Witness (sure_serve of_lazy leaves_fst)
variable [ps : Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}

/-- The moves that hand party `i` the reply before round 4. -/
def opens (i : ℕ) : Move (scheme Q) → Bool | .step j _ (.inr (.sum _)) => j = i | _ => false
/-- A mark on the moves of the scheme's game, as a mark on the moves of both halves. -/
def lifted (mark : Move (scheme Q) → Bool) : Play Q Z C R → Bool | .base (.inl x) => mark x | _ => false
/-- The run is that of `i₀` in a block, and it answered its first reply: it waits for an echo, or it had a second reply. -/
def Sent (x : Fin Z.n × Digest (Z.setup C R) × Option Echo) : Prop :=
  (∃ S h o k, x.2.1.1.kind = .batch S h o k) ∧ (honest x.2.1.1.old).head? = some x.1 ∧ (2 ≤ x.2.1.2.length ∨ x.2.1.2 ≠ [] ∧ x.2.2.isSome)
/-- The functionality with a trusted coin, and the goal `win`. -/
def trusting {α : Type} (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (win : Goal (scheme Q) α) : After (face Q Z C R) α :=
  let K := drawn Q true Z C R; ⟨K.σ, K.Z, K.V, K.ν, K.init, K.answer, K.enter, fun a w => (decide ·) <$> win a w.1.1⟩
section
omit ps
/-- **Round 4 of each honest signer is needed.** -/
def Silent : Prop := ∀ [Params] (Z : Members) C R n i (A : _ → Plays caps Z C R (Session τ × Request τ)), i ∉ C →
  (∀ x, (A x).Calls (lifted (opens i)) 0) → (∀ x, Leaves (i ∈ ·.2.signers) (A x)) → played caps Z C R built n A = 0
/-- **The cap binds.** At the end of any play under the rules, a look at the runs shows at most `Q.blocks` runs of `i₀` that opened toss 1 of a block. -/
def Capped : Prop := ∀ [Params] (Q : Caps) (Z : Members) C R n (A : _ → Plays Q Z C R Unit),
  ((judged Q Z C R fun l _ => pure (Q.blocks < l.countP fun x => decide (Sent x))).real (rules n)).chance
    (fun i => (A i).serve (admit Q) 0 >>= fun _ => call MoulinBlock.Engine.Move.look) = 0
/-- **The coin must be written.** Against the functionality with a trusted coin, the simulator without the step of `tossing` never
meets the goal. -/
def Unwritten : Prop := ∀ [Params] (Z : Members) C R n (A : _ → Plays caps Z C R (Session τ × Request τ)),
  (trusting caps Z C R built).ideal.chance ((simulator (rules n)).run fun i => Prod.fst <$> (A i).serve (admit caps) 0) = 0
end

attribute [local irreducible] Prog.Same handed redrawn MoulinBlock.Engine.crs MoulinBlock.Engine.trapdoor layout
variable {i n : ℕ} {α : Type}
def cost (mark : Move (scheme Q) → Bool) : Play Q Z C R → ℕ
  | .base (.inl (.ideal _ (.inl (.coin _)))) => 0
  | x => (lifted mark x).toNat
/-- The rules around the engine make no marked move of their own. -/
theorem admit_marked {mark : Move (scheme Q) → Bool} (h : ∀ j c o, mark (.step j c (.inl (.other (.coin c o)))) = false) (x : Play Q Z C R) (k : ℕ) :
    Law.Calls (lifted mark) (admit Q x k) (cost mark x) := by
  have one (y : Play Q Z C R) {γ : Type} (f : y.Reply → γ) {k : ℕ} (h : (lifted mark y).toNat ≤ k) :
      Law.Calls (lifted mark) (f <$> (call y : Plays Q Z C R _)) k := ⟨h, fun _ => trivial⟩
  rcases x with (x | x) | ⟨j, ⟨_ | _ | _⟩⟩ | _ | _ | _ | _ | _
  · rcases x with _ | _ | _ | ⟨_, (_ | _ | _ | _) | _⟩ <;> first | exact one _ _ le_rfl | trivial
  · exact one _ _ le_rfl
  · exact one _ _ le_rfl
  · exact ⟨le_rfl, fun l => ⟨(congrArg Bool.toNat (h ..)).le, fun r => calls_ite (one _ _ (Nat.zero_le _)) trivial⟩⟩
  · exact one _ _ le_rfl
  · exact one _ _ le_rfl
  · exact one _ _ le_rfl
  · exact ⟨le_rfl, fun l => one _ _ le_rfl⟩
  · exact ⟨le_rfl, fun l => calls_ite (calls_ite (one _ _ le_rfl) trivial) (one _ _ le_rfl)⟩
  · exact one _ _ le_rfl
theorem never {win : Goal (scheme Q) α} {B : _ → Plays Q Z C R α} (h : ∀ g s x, ∀ r ∈ (fixed g ((B x).serve (real s n) (start Q Z C R))).support,
    Leaves (¬ ·) (win r.1 r.2.2.1.1)) : ((judged Q Z C R win).real (rules n)).chance B = 0 := by
  rw [chance_judged n win B _ (play_real n win B), (PMF.apply_eq_zero_iff ..).2 fun m => ?_, ENNReal.toReal_zero]
  obtain ⟨g, -, m⟩ := of_lazy _ m
  obtain ⟨s, -, m⟩ := (PMF.mem_support_bind_iff ..).1 (Middle.fixed_bind' g _ _ ▸ m)
  obtain ⟨r, hr, m⟩ := (PMF.mem_support_bind_iff ..).1 (Middle.fixed_bind' g _ _ ▸ m)
  obtain ⟨b, m, e⟩ := (PMF.mem_support_map_iff ..).1 (fixed_map' g _ _ ▸ m)
  obtain ⟨P, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 (fixed_map' g _ (win r.1 r.2.2.1.1) ▸ m)
  exact MoulinUnaided.Core.fix_leaves g (h g s _ r hr) P m' (by simpa using e)

/-! ## Round 4 is needed -/
/-- Party `i` is honest and has sent nothing in round 4. -/
def Mute (i : ℕ) (c : Config (scheme caps)) : Prop := ¬ c.log.Corrupt i ∧ ∀ a, last a → c.shared.2.sent a i = none
theorem Mute.loses {c : Config (scheme caps)} (h : Mute i c) {x : Session τ × Request τ} (hi : i ∈ x.2.signers) : Leaves (¬ ·) (built x c) :=
  Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun _ _ ⟨_, sid, a, _, _, _, _, _, all⟩ => by
    obtain ⟨b, -, -, hS, -, _, _, _, _, -, -, -, -, s, -⟩ := all i hi h.1
    have := Option.ite_none_right_eq_some.1 s |>.1 i (mem_filter.2 ⟨show i ∈ b.task.S from hS ▸ hi, h.1⟩)
    cases (congrArg Option.isSome (h.2 _ rfl)).symm.trans this
theorem step_sent {j n m bad} (x) (hx : opens (Q := caps) i (.step j n x) = false) (z) :
    Leaves (fun r => ∀ a, last a → r.2.2.sent a i = z.2.sent a i) ((Machine.step j n m x).serve (Witness.Stops.link bad j) z) := by
  refine (leaves_marked (T := fun _ => True) (I := fun s : Witness.Stops.Shared => ∀ a, last a → s.2.sent a i = z.2.sent a i)
    (fun y s e h => ?_) (step_calls x rfl) (Leaves.of_forall (fun _ => trivial) _) z fun _ _ => rfl).mono fun _ h => h.2
  rcases y with (y | _ | ⟨sid, u, new⟩ | _ | _) | y
  · exact fun _ => h
  · cases e
  · exact Leaves.bind (Leaves.map _ (Leaves.of_forall (fun _ => by exact h) _)) fun _ => id
  · exact Leaves.bind (Leaves.map _ (Leaves.of_forall (fun _ => by exact h) _)) fun _ => id
  · cases e
  · show ∀ a, last a → (ite _ _ _ : _ × Witness.Stops.Shared).2.2.sent a i = _
    split_ifs
    · exact h
    refine fun a l => Eq.trans ?_ (h a l)
    cases y with
    | send a' v =>
      simp only [Board.act]
      split_ifs; swap; · rfl
      refine (Middle.put_apply ..).trans (if_neg ?_)
      rintro ⟨rfl, rfl⟩
      simp only [stray, l, Bool.true_and, Bool.not_eq_false'] at e
      rcases x with _ | x; · cases e
      cases x <;> first | exact Bool.noConfusion e | simp [opens] at hx
    | release a' => simp only [Board.act]; split; split_ifs <;> rfl; rfl
    | passes a' => simp only [Board.act]; split_ifs <;> rfl
    | _ => rfl
theorem early_mute {x c} (hx : opens i x = false) (h : Mute i c) : Leaves (Mute i ·.2) ((model caps).answer x c) := by
  by_cases q : ∀ j n y, x ≠ .step j n y
  · exact (answer_other q).mono fun r ⟨e₁, _, e₃, _⟩ => ⟨e₁ ▸ h.1, e₃ ▸ h.2⟩
  push Not at q
  obtain ⟨j, n, y, rfl⟩ := q
  exact answer_step (Mute i) h ((step_sent y hx _).mono fun r s =>
    ⟨fun m => h.1 ((List.mem_cons.1 m).resolve_left nofun), fun a l => (s a l).trans (h.2 a l)⟩)
theorem move_mute (g : Middle.Table) (s) (y : Play caps Z C R) (t : Under caps Z C R) (m : lifted (opens i) y = false)
    (u : Mute i t.2.1.1) : ∀ r ∈ (fixed g (real s n y t)).support, Mute i r.2.2.1.1 := fun r hr => by
  by_cases q : ∃ x, y = .base x
  · obtain ⟨x | x, rfl⟩ := q
    · rw [show real s n (.base (.inl x)) t = _ from (serve_call ..).symm.trans (below_real s n x t), fixed_map', PMF.mem_support_map_iff] at hr
      obtain ⟨r, hr, rfl⟩ := hr
      by_cases ho : Open caps t.2.1.2 x
      · rw [gate_open ho] at hr; exact MoulinUnaided.Core.fix_leaves g (early_mute m u) r hr
      · obtain ⟨a, e⟩ := gate_shut ho
        rw [e] at hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact u
    · rw [real, MoulinBlock.Engine.answer, if_neg nofun] at hr
      cases (PMF.mem_support_pure_iff ..).1 hr; exact u
  rw [real, fixed_map', PMF.mem_support_map_iff] at hr
  obtain ⟨r, hr, rfl⟩ := hr
  let e : Top (face caps Z C R) → Bool | .base (.inr (none, .toss ..)) => false | .base _ => true | _ => false
  refine sure_serve g (B := fun z : (Config (scheme caps) × Lives) × Tossed (Z.setup C R) => Mute i z.1.1) (mark := e) (fun y z m hz => ?_) _
    (cnt_mode (e := e) (fun _ _ => rfl) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (rules n) s y (fun _ _ _ w a => ?_)
      (fun x e => (q ⟨x, e⟩).elim) t.1) t.2 u r hr
  · refine MoulinUnaided.Core.fix_leaves g ?_
    rcases y with (y | ⟨_ | v, _ | _⟩) | _ | ⟨v, o⟩ <;> first | cases m | skip
    · show Leaves _ (ite _ _ _)
      split_ifs; exacts [fun _ => hz, hz]
    · exact fun _ => hz
    · show Leaves _ ((rest caps Z C R).handOver v o z)
      rw [Rest.handOver, if_pos trivial]
      refine Leaves.map _ ?_
      show Leaves _ (ite _ _ _)
      split_ifs; exacts [fun _ => hz, hz]
  · simp only [MoulinBlock.Engine.real]
    cases w.entry (rules n) s a
    exacts [trivial, .call le_rfl]
omit ps in
theorem silent : Silent := fun Z C R n i A hi c l => never fun g s x r hr => by
  have calls : Law.Calls (lifted (opens i)) (Prod.fst <$> (A x).serve (admit caps) 0) 0 := Law.calls_map.2 (serve_calls
    (fun y k => Law.calls_mono (admit_marked (fun _ _ _ => rfl) y k) (by unfold cost; split; exacts [Nat.zero_le _, le_rfl])) (c x).law 0)
  have mute := sure_serve g (B := fun t : Under caps Z C R => Mute i t.2.1.1) (move_mute g s) _ calls (start caps Z C R)
    ⟨by simp [start, Log.Corrupt, hi], fun _ _ => rfl⟩ r hr
  exact mute.loses (MoulinUnaided.Core.fix_leaves g (leaves_fst (P := (i ∈ ·.2.signers)) (Leaves.map Prod.fst (leaves_fst (l x) _ _)) _ _) r hr)

/-! ## The cap -/
section
variable {G : Engine.Setup} {F : Face G} {β γ : Type} {μ : Mode F}
def Lv (P : β → Prop) (p : Mid F β) : Prop := Leaves P (ofCoins p)
omit ps
theorem Lv.bind {P : β → Prop} {P' : γ → Prop} {p : Mid F β} {f : β → Mid F γ} (h : Lv P p) (h' : ∀ b, P b → Lv P' (f b)) : Lv P' (p >>= f) := by
  unfold Lv; erw [ofCoins_bind']; exact Leaves.bind h h'
theorem Lv.any {P' : γ → Prop} {p : Mid F β} {f : β → Mid F γ} (h' : ∀ b, Lv P' (f b)) : Lv P' (p >>= f) :=
  Lv.bind (Leaves.of_forall (fun _ => trivial) _) fun b _ => h' b
theorem Lv.ite {P : β → Prop} {p p' : Mid F β} {b : Prop} {i : Decidable b} (h : b → Lv P p) (h' : Lv P p') : Lv P (@ite _ b i p p') := by
  cases i; exacts [h', h ‹_›]
/-- The run is that of `i₀` in a block, and it answered its first reply. -/
def Went (a : MoulinBlock.Engine.Run G) : Prop :=
  (∃ S h o k, a.dg.1.kind = .batch S h o k) ∧ (honest a.dg.1.old).head? = some a.party ∧ (2 ≤ a.dg.2.length ∨ a.dg.2 ≠ [] ∧ a.wait.isSome)
def went (w : World G) : ℕ := w.runs.countP fun a => decide (Went a)
theorem count_set {l : List (MoulinBlock.Engine.Run G)} {c a b k} (ha : l[c]? = some a) (h : Went b → Went a ∨ k = 1) :
    (l.set c b).countP (fun a => decide (Went a)) ≤ l.countP (fun a => decide (Went a)) + k := by
  obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  have pos : Went l[c] → 0 < l.countP fun a => decide (Went a) := fun q => List.countP_pos_iff.2 ⟨_, List.getElem_mem hc, decide_eq_true q⟩
  rw [List.countP_set hc]
  by_cases hb : Went b
  · rcases h hb with q | rfl
    · have := pos q; simp only [q, hb, decide_true, if_true]; omega
    · simp only [hb, decide_true, if_true]; omega
  · simp only [hb, decide_false, Bool.false_eq_true, if_false]; omega
theorem lv_settle (w : World G) (c a p) : Lv (fun r => ∃ b, r.2.runs = w.runs.set c b ∧ b.party = a.party ∧ b.dg = a.dg ∧
    (b.wait.isSome → r.1.isSome)) (w.settle μ c a p) := Lv.any fun
  | .inr _ => ⟨_, rfl, rfl, rfl, fun _ => rfl⟩
  | .inl none => ⟨_, rfl, rfl, rfl, nofun⟩
  | .inl (some k) => by
    by_cases q : μ.stops a k <;> simp only [q, if_true, if_false] <;> exact ⟨_, rfl, rfl, rfl, nofun⟩
theorem lv_four (w : World G) (d) : Lv (fun r => r.2.runs = w.runs) (w.four μ d) := by
  unfold World.four
  cases w.fours.lookup d.near
  exacts [Lv.any fun _ => rfl, rfl]
def First (w : World G) (c : ℕ) : Prop :=
  ∃ a ∈ w.runs[c]?, (∃ S h o k, a.dg.1.kind = .batch S h o k) ∧ (honest a.dg.1.old).head? = some a.party ∧ a.dg.2 = []
theorem lv_reply (ρ s) (w : World G) (c r h o) : Lv (fun y => went y.2 ≤ went w + y.1.isSome.toNat ∧ (¬ First w c → went y.2 ≤ went w))
    (MoulinBlock.Engine.answer ρ s μ (.reply c r h o) w) := by
  simp only [MoulinBlock.Engine.answer]
  split
  swap; · exact ⟨Nat.le_add_right .., fun _ => le_rfl⟩
  rename_i a ha
  split
  swap; · exact ⟨Nat.le_add_right .., fun _ => le_rfl⟩
  rename_i e k hw
  have go (w' : World G) (hr : w'.runs = w.runs) (a' : MoulinBlock.Engine.Run G) (h1 : a'.party = a.party) (h2 : a'.dg = (a.dg.1, r :: a.dg.2)) (p) :
      Lv (fun y => went y.2 ≤ went w + y.1.isSome.toNat ∧ (¬ First w c → went y.2 ≤ went w)) (w'.settle μ c a' p) := by
    refine Leaves.mono (lv_settle w' c a' p) fun y ⟨b, e1, e2, e3, e4⟩ => ?_
    rw [went, e1, hr]
    have old (z : a.dg.2 ≠ []) (q : Went b) : Went a := by
      obtain ⟨q1, q2, -⟩ := q
      rw [e3, h2] at q1 q2; rw [e2, h1] at q2
      exact ⟨q1, q2, .inr ⟨z, by rw [hw]; rfl⟩⟩
    refine ⟨count_set ha fun q => ?_, fun no => count_set (k := 0) ha fun q => .inl (old (fun z => no ⟨a, ha, ?_⟩) q)⟩
    · by_cases z : a.dg.2 = []
      · have q3 := q.2.2
        rw [e3, h2] at q3
        exact .inr (by rw [e4 (q3.resolve_left (by simp [z])).2]; rfl)
      · exact .inl (old z q)
    · obtain ⟨q1, q2, -⟩ := q
      rw [e3, h2] at q1 q2; rw [e2, h1] at q2
      exact ⟨q1, q2, z⟩
  refine Lv.ite (fun _ => Lv.ite (fun _ => (lv_four w _).bind fun g hg => go _ hg _ (by rfl) (by rfl) _) (go _ rfl _ (by rfl) (by rfl) _)) ?_
  have := count_set (k := 0) (b := { a with wait := none }) ha fun q => .inl ⟨q.1, q.2.1, q.2.2.imp_right fun z => nomatch z.2⟩
  exact ⟨this.trans (Nat.le_add_right ..), fun _ => this⟩
theorem lv_other (ρ s) (w : World G) (x : MoulinBlock.Engine.Move F) (hx : ∀ c r h o, x ≠ .reply c r h o) :
    Lv (fun y => went y.2 ≤ went w) (MoulinBlock.Engine.answer ρ s μ x w) := by
  cases x <;> simp only [MoulinBlock.Engine.answer]
  · exact Lv.ite (fun _ => Lv.any fun _ => le_rfl) le_rfl
  · refine Lv.ite (fun _ => Lv.any fun r => ?_) le_rfl
    rcases r with x | _
    swap; · exact le_rfl
    refine Leaves.mono (lv_settle _ _ _ _) fun y ⟨b, e1, e2, e3, _⟩ => ?_
    rw [went, e1]
    refine (count_set (k := 0) List.getElem?_concat_length fun q => ?_).trans ?_
    · have := q.2.2; rw [e3] at this; simp at this
    · simp [went, List.countP_append, Went]
  · rename_i c
    show went (Option.elim _ _ _ : _ × World G).2 ≤ _
    cases e : w.runs[c]?.filter (·.kept.isNone) with
    | none => exact le_rfl
    | some a => exact count_set (k := 0) (Option.filter_eq_some_iff.1 e).1 fun q => .inl ⟨q.1, q.2.1, q.2.2.imp_right fun z => nomatch z.2⟩
  · exact Lv.ite (fun _ => Lv.ite (fun _ => (lv_four w _).bind fun _ e => (congrArg (List.countP _) e).le) le_rfl) le_rfl
  · split
    · exact Lv.ite (fun _ => Lv.any fun r => by show went (ite _ _ _) ≤ _; split_ifs <;> exact le_rfl) le_rfl
    · exact le_rfl
  · exact (hx _ _ _ _ rfl).elim
  · exact le_rfl
end
theorem real_look (s) (t : Under Q Z C R) : real s n .look t = pure (t.1.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1)), t) := rfl
theorem real_world (s) (x : Play Q Z C R) {P : x.Reply × World (Z.setup C R) → Prop} (t : Under Q Z C R)
    (h : Lv P (MoulinBlock.Engine.answer (rules n) s (MoulinBlock.Engine.real (rules n) s) x t.1)) : Leaves (fun r => P (r.1, r.2.1)) (real s n x t) :=
  Leaves.map _ (leaves_fst h _ _)
theorem admit_went (s) (x : Play Q Z C R) (k) (t : Under Q Z C R) (h : k ≤ Q.blocks ∧ went t.1 ≤ k) :
    Leaves (fun r => r.1.2 ≤ Q.blocks ∧ went r.2.1 ≤ r.1.2) ((admit Q x k).serve (real s n) t) := by
  have world (y : Play Q Z C R) (hy : ∀ c r h o, y ≠ .reply c r h o) (t : Under Q Z C R) :
      Leaves (fun r => went r.2.1 ≤ went t.1) (real s n y t) := real_world s y t (lv_other _ _ _ y hy)
  have one (y : Play Q Z C R) (hy : ∀ c r h o, y ≠ .reply c r h o) (t : Under Q Z C R) (h' : went t.1 ≤ k) :
      Leaves (fun r => r.1.2 ≤ Q.blocks ∧ went r.2.1 ≤ r.1.2) (((·, k) <$> (call y : Plays Q Z C R _)).serve (real s n) t) := by
    rw [serve_map, serve_call]
    exact Leaves.map _ ((world y hy t).mono fun _ q => ⟨h.1, q.trans h'⟩)
  have no {y : Play Q Z C R} (e : (y matches .reply ..) = false) (c r h o) : y ≠ .reply c r h o := fun q => by subst q; cases e
  rcases x with (x | x) | ⟨j, ⟨_ | _ | _⟩⟩ | _ | _ | ⟨c, v⟩ | ⟨c, r, he, o⟩ | _
  · rcases x with _ | _ | _ | ⟨_, (_ | _ | _ | _) | _⟩ <;> first | exact h | exact one _ (no rfl) t h.2
  · exact one _ (no rfl) t h.2
  · exact one _ (no rfl) t h.2
  · simp only [admit, serve_seq, serve_call, real_look, pure_bind]
    refine Leaves.bind (world _ (no rfl) t) fun r q => ?_
    split_ifs
    exacts [one _ (no rfl) _ (q.trans h.2), ⟨h.1, q.trans h.2⟩]
  · exact one _ (no rfl) t h.2
  · exact one _ (no rfl) t h.2
  · exact one _ (no rfl) t h.2
  · simp only [admit, serve_seq, serve_call, real_look, pure_bind]
    exact one (.pass c (@ite Entry _ (_) { v with sid := c } v)) (no rfl) t h.2
  · simp only [admit, serve_seq, serve_call, real_look, pure_bind]
    have go := real_world (n := n) s (.reply c r he o) t (lv_reply _ _ _ c r he o)
    split_ifs with h1 h2
    · rw [serve_map, serve_call]
      refine Leaves.map _ (go.mono fun y q => ?_)
      have : y.1.isSome.toNat ≤ 1 := Bool.toNat_le _
      have := q.1
      dsimp only at this ⊢
      exact ⟨by omega, by omega⟩
    · exact h
    · rw [serve_map, serve_call]
      refine Leaves.map _ (go.mono fun y q => ⟨h.1, ?_⟩)
      exact (q.2 fun ⟨a, ha, ⟨_, _, _, _, e⟩, u⟩ => h1 ⟨(a.party, a.dg, a.wait.bind (·.1)), by rw [List.getElem?_map, ha]; rfl,
        by dsimp only; rw [e], u⟩).trans h.2
  · exact one _ (no rfl) t h.2
theorem served_went (s) (p : Plays Q Z C R α) : Leaves (fun r => went r.2.1 ≤ Q.blocks) ((p.serve (admit Q) 0).serve (real s n) (start Q Z C R)) := by
  rw [serve_serve_pair]
  exact Leaves.map _ ((Leaves.serve (B := fun u : ℕ × Under Q Z C R => u.1 ≤ Q.blocks ∧ went u.2.1 ≤ u.1)
    (fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (admit Q x u.1).serve (real s n) u.2)
    (fun y u h => Leaves.map _ (admit_went s y u.1 u.2 h)) p (0, start Q Z C R) ⟨Nat.zero_le _, le_rfl⟩).mono fun _ h => h.2.trans h.1)
omit ps in
theorem capped : Capped := fun Q Z C R n A => never fun g s x r hr => by
  have : Leaves (fun r => ¬ Q.blocks < List.countP (fun x => decide (Sent x)) r.1) (((A x).serve (admit Q) 0 >>= fun _ =>
      (call MoulinBlock.Engine.Move.look : Plays Q Z C R _)).serve (real s n) (start Q Z C R)) := by
    rw [serve_seq]
    refine Leaves.bind (served_went s (A x)) fun y h => ?_
    rw [serve_call, real_look]
    refine not_lt.2 (le_trans ?_ h)
    rw [List.countP_map]
    refine List.countP_mono_left fun a _ q => decide_eq_true ?_
    obtain ⟨q1, q2, q3⟩ := of_decide_eq_true q
    exact ⟨q1, q2, q3.imp_right fun z => ⟨z.1, by cases e : a.wait; exacts [by simp [e] at z, rfl]⟩⟩
  exact MoulinUnaided.Core.fix_leaves g this r hr

/-! ## The coin must be written -/
theorem coin_still {x c} (hx : Witness.Stops.asksCoin x = false) (h : Tied c ∧ c.shared.1.1.coins = []) :
    Leaves (fun r => Tied r.2 ∧ r.2.shared.1.1.coins = []) ((model caps).answer x c) := by
  refine (tied x c h.1).and ?_
  by_cases q : ∀ i n y, x ≠ .step i n y
  · refine (answer_other q).mono fun r ⟨_, _, _, _, e₃, _⟩ => ?_
    obtain e₃ | ⟨_, _, _, rfl, -⟩ := e₃
    exacts [e₃.trans h.2, nomatch hx]
  push Not at q
  obtain ⟨i, n, y, rfl⟩ := q
  exact answer_step (·.shared.1.1.coins = []) h.2 ((step_same y (Leaves.of_forall (fun _ => trivial) _) _).mono fun r ⟨_, _, _, s, _⟩ => s.trans h.2)
theorem entered_tied {w : Config (scheme caps) × Lives} {sid t L f} (tk : Takes caps true C w.1.shared.1.1 sid t)
    (h : Tied w.1 ∧ w.1.shared.1.1.coins = []) : Tied (entered caps true C w sid t L f).1 ∧ (entered caps true C w sid t L f).1.shared.1.1.coins = [] := by
  obtain ⟨new, tk⟩ := tk
  have e : w.1.shared.1.1.Tossed sid t ∧ (enrol caps true C w.1.shared.1.1 sid t).named =
      update w.1.shared.1.1.named sid (some (t, ⟨0, 0, 0, 0, 0, 0, 0⟩)) := by
    unfold enrol Prep.name at tk ⊢
    dsimp only at tk ⊢
    split_ifs at tk ⊢ with v u
    all_goals first | exact ⟨u.2.2.2, rfl⟩ | (rw [new] at tk; cases tk) | exact absurd rfl v
  refine ⟨⟨fun j u N q => ?_, fun i => (h.1.2 i).mono fun j _ p => ⟨p.1, p.2.imp fun _ q => ?_⟩⟩, h.2⟩
  · replace q : (enrol caps true C w.1.shared.1.1 sid t).named j = some (u, N) := q
    rw [e.2] at q
    refine Witness.Stops.tossed_mono (b := w.1.shared.1.1) (fun _ _ => id) ?_
    by_cases c : j = sid
    · subst c; rw [update_self] at q; cases q; exact e.1
    · exact h.1.1 _ _ _ ((update_of_ne c ..).symm.trans q)
  · show (enrol caps true C w.1.shared.1.1 sid t).named j = _
    rw [e.2]; exact (update_of_ne (fun c => by rw [c, new] at q; cases q) ..).trans q
/-- The calls of the ideal game that ask for a coin. -/
def asks : (face caps Z C R).Q → Bool | .inl x => Witness.Stops.asksCoin x | _ => false
theorem uncoined {B : _ → Prog (face caps Z C R).Q (face caps Z C R).R (Session τ × Request τ)} (hB : ∀ i, Law.Calls asks (B i) 0) :
    (trusting caps Z C R built).ideal.chance B = 0 := by
  rw [After.ideal, (Hop.fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1, (PMF.apply_eq_zero_iff ..).2 fun m => ?_, ENNReal.toReal_zero]
  obtain ⟨g, -, m⟩ := of_lazy _ m
  replace m : true ∈ (fixed g ((B ((), fun i => if i ∈ C then some .init else none)).serve (trusting caps Z C R built).answer (start caps Z C R).2 >>=
    fun r => (decide ·) <$> built r.1 r.2.1.1)).support := m
  obtain ⟨r, hr, m⟩ := (PMF.mem_support_bind_iff ..).1 (Middle.fixed_bind' g _ _ ▸ m)
  obtain ⟨P, m', e⟩ := (PMF.mem_support_map_iff ..).1 (fixed_map' g _ (built r.1 r.2.1.1) ▸ m)
  have T := sure_serve g (B := fun z : (Config (scheme caps) × Lives) × Tossed (Z.setup C R) => Tied z.1.1 ∧ z.1.1.shared.1.1.coins = [])
    (mark := asks) (fun y z m hz => MoulinUnaided.Core.fix_leaves g ?_) _ (hB _) (start caps Z C R).2 ⟨Witness.Stops.tied_init _ _, rfl⟩ r hr
  · refine MoulinUnaided.Core.fix_leaves g (P := (¬ ·)) ?_ P m' (by simpa using e)
    refine Leaves.bind (P := fun v => v → (model caps).Live r.2.1.1.log true r.1.1 r.1.2)
      (Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun _ _ h => h.1) fun v hv q => coinless T.1 T.2 (hv q.1) q.2
  rcases y with y | ⟨_ | v, _ | ⟨a, u, out⟩⟩
  · refine Leaves.map _ (Leaves.map _ ?_)
    by_cases ho : Open caps z.1.2 y
    · rw [gate_open ho]; exact coin_still m hz
    · obtain ⟨a, e⟩ := gate_shut ho
      rw [e]; exact hz
  · show Leaves _ (ite _ _ _)
    split_ifs; exacts [fun _ => hz, hz]
  · exact hz
  · exact hz
  · show Leaves _ ((draw caps true Z C R).functionality layout (.inr (some v, .final a u out)) z)
    rw [MoulinBlock.Engine.Draw.functionality]
    split_ifs; swap; · exact hz
    refine Leaves.map _ ?_
    rw [draw]
    split_ifs with tk; exacts [fun _ => entered_tied tk hz, hz]
omit ps in
theorem unwritten : Unwritten := fun Z C R n A => uncoined fun i => by
  let e : Top (face caps Z C R) → Bool | .base y => asks y | _ => false
  have ideal {β : Type} {q : Mid (face caps Z C R) β} {m} (h : Cnt e q m) : Law.Calls (onBelow asks) (inIdeal q) m :=
    via_calls (fun | .base _ => ⟨le_rfl, fun _ => trivial⟩ | .draw .. => fun _ _ => trivial | .enter .. => trivial) h
  unfold Layer.run aside
  refine Law.calls_map.2 (serve_calls (c := onBelow asks) (fun x T => ?_) ?_ _)
  · rcases x with x | x
    exacts [⟨le_rfl, fun _ => trivial⟩, x.elim]
  refine Hop.calls_le (n := 0) (m := 0) (ideal ((cnt_crs.bind (m := 0) fun _ => (cnt_trapdoor fun _ _ => rfl).bind (m := 0)
    fun _ => trivial))) (fun y => Hop.calls_le (n := 0) (m := 0) (serve_calls (c := lifted Witness.Stops.asksCoin) (fun x t => ideal (.map _
      (cnt_answer (e := e) (fun _ _ => rfl) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => rfl) _ _ _ _ _ _ x
        (fun _ _ _ _ _ _ => ⟨Nat.zero_le _, fun _ => trivial⟩) (fun y h o => by subst h; cases y; exacts [le_rfl, nomatch o]) _)))
      (Law.calls_map.2 (serve_calls (c := fun _ => false) (fun x k => Law.calls_mono (admit_marked (fun _ _ _ => rfl) x k) ?_)
        (Prog.Calls.none _ 0).law 0)) _) (fun _ => trivial) le_rfl) le_rfl
  rcases x with (x | x) | _ | _ | _ | _ | _ | _ <;> first | exact le_rfl | skip
  rcases x with _ | _ | _ | ⟨_, (_ | _ | _ | _) | _⟩ <;> exact le_rfl
end Block.Joined.Path
