import MoulinMajority.Sealed.Identify.Named
import MoulinMajority.Sealed.Identify.Proof.ValuesWalk
import MoulinMajority.Sealed.Identify.Proof.EndsTop
import MoulinMajority.Sealed.Identify.Proof.Forms
/-! # The log of named parties -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding Memory Need Out)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt ev_hash wants_hash eval_inner)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {dec : Reader G} {c : Party G → ℕ} {j : Party G}
theorem noting_grows (p : Code D α) : ∀ l : Finset (Party G), j ∈ l → Leaves (fun r => j ∈ r.2) (p.serve noting l) := by
  induction p with
  | ret a => exact fun _ => id
  | draw q k ih => exact fun l u b => ih b l u
  | ask x k ih => rcases x with x | x; exacts [fun l u r => ih r l u, fun l u r => ih r _ (mem_union_left _ u)]
theorem leaves_serve {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} (f : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) :
    ∀ s, Leaves P p → Leaves (fun r => P r.1) (p.serve f s) := by
  have b {β γ : Type} {P : γ → Prop} (q : Prog Q' R' β) (g : β → Prog Q' R' γ) (u : ∀ a, Leaves P (g a)) : Leaves P (q.bind g) := by
    induction q with
    | ret a => exact u a
    | draw _ k ih => exact ih
    | ask _ k ih => exact ih
  induction p with
  | ret a => exact fun _ => id
  | draw q k ih => exact fun s u b => ih b s (u b)
  | ask x k ih => exact fun s u => b _ _ fun r => ih r.1 r.2 (u _)
theorem Wn.named {o : Table G} {p : Code D α} {Q : α → St D → Prop} (B : Cheaters D) (off : B.OffZero) (h : Wn o j p z Q) (l) (σ : B.σ) :
    ∀ r ∈ (fixed o (((p.serve noting l).serve (cheat B) σ).serve (model D).answer z.1)).support, j ∉ r.1.1.2 → ∃ tr, Q r.1.1.1 (r.2, tr) := by
  induction p generalizing z σ l with
  | ret a => intro r hr _; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨z.2, h⟩
  | draw p k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (h b hb) l σ r hr
  | ask x k ih =>
    intro r hr no
    rcases x with x | x
    · change r ∈ (fixed o (((model D).answer x z.1).bind _)).support at hr
      rw [show ∀ (p : Prog _ _ _) f, Prog.bind p f = p >>= f from fun _ _ => rfl, Hop.fixed_bind, fixed_answer, PMF.pure_bind] at hr
      exact ih _ (z := (does o x z).2) h l σ r hr no
    change r ∈ (fixed o (Prog.serve _ (cheat B (.inr x) σ >>= fun y => ((k y.1).serve noting (l ∪ y.1.mute)).serve (cheat B) y.2) z.1)).support at hr
    rw [serve_then, Hop.fixed_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have n : j ∉ y.1.1.mute := fun a => no (leaves_end (leaves_serve _ _ _ (noting_grows _ _ (mem_union_right _ a))) _ _ r hr)
    rw [cheat, serve_then, Hop.fixed_bind] at hy
    obtain ⟨u, hu, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    have e : y.2 = u.2 := by
      cases hs : x.2.salt <;> rw [hs] at hy
      · cases (PMF.mem_support_pure_iff ..).1 hy; rfl
      · obtain ⟨v, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
        cases (PMF.mem_support_pure_iff ..).1 hy; rfl
    exact ih y.1.1 (z := noted x (u.2, z.2)) (h y.1.1 _ n (free_of_calls (B.apart x σ) u hu) (calm_of_calls (off j x σ) u hu)) _ y.1.2 r (by rw [e] at hr; exact hr) no
theorem naming_eq (B : Cheaters D) (n) (y : Start D) : B.naming dec n y = Prod.fst <$> (namingCode dec n y).serve (cheat B) (B.first y) := by
  unfold Cheaters.naming
  refine congrArg (_ <$> Prog.serve · _ _) (funext fun x => funext fun s => ?_)
  rcases x with x | x <;> rfl
theorem noting_drops (p : Code D α) : ∀ l, Prod.fst <$> p.serve noting l = p := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw q k ih => exact fun l => congrArg (Prog.draw q) (funext fun b => ih b l)
  | ask x k ih => rcases x with x | x <;> exact fun l => congrArg (Prog.ask _) (funext fun r => ih r _)
theorem joined_naming (G : Setup) (V : Type) (D : Form G V) (dec) (B : Cheaters D) (n z) : B.joined dec n z = (fun y => (y.1.1, y.2)) <$> B.naming dec n z := by
  rw [joined_eq, naming_eq, namingCode, Common.serve_map, ← noting_drops (StateT.run _ _) ∅, coordCode, Common.serve_map, Common.serve_map, Common.serve_map]
  simp only [Functor.map_map]
theorem leaves_then {Q β γ : Type} {R : Q → Type} {P : β → Prop} {P' : γ → Prop} (q : Prog Q R β) (g : β → Prog Q R γ) (h : Leaves P q) (u : ∀ a, P a → Leaves P' (g a)) :
    Leaves P' (q.bind g) := by
  induction q with
  | ret a => exact u a h
  | draw _ k ih => exact fun b => ih b (h b)
  | ask _ k ih => exact fun b => ih b (h b)
theorem spared_unlogged {B : Cheaters D} (sp : B.Spare j) (p : Code D α) : ∀ l σ, j ∉ l → Leaves (fun r => j ∉ r.1.2) ((p.serve noting l).serve (cheat B) σ) := by
  induction p with
  | ret a => exact fun _ _ => id
  | draw q k ih => exact fun l σ u b => ih b l σ u
  | ask x k ih =>
    rcases x with x | x
    · exact fun l σ u r => ih r l σ u
    · intro l σ u
      show Leaves _ ((cheat B (.inr x) σ).bind fun y => ((k y.1).serve noting (l ∪ y.1.mute)).serve (cheat B) y.2)
      refine leaves_then (P := fun y : Answer G × B.σ => j ∉ y.1.mute) _ _ (leaves_then _ _ (sp x σ).1 fun a m => ?_) fun a m => ih a.1 _ _ (by simp [u, m])
      cases x.2.salt
      · exact m
      · exact fun _ => m
theorem namesDropped : NamesDropped := fun G V D dec B n z => by
  refine ⟨joined_naming G V D dec B n z, ?_, fun j sp => ?_⟩
  · conv_lhs => rw [← noting_drops (coordCode dec n z) ∅]
    rw [namingCode, Functor.map_map, Functor.map_map]
  · rw [naming_eq, namingCode, Common.serve_map, Functor.map_map]
    exact One.leaves_map _ _ (spared_unlogged sp _ _ _ (notMem_empty j))
theorem tally_naming (B : Cheaters D) (n z) : Tally (!·.isOracle) G.n (B.naming dec n z) 0 fun y k => y.2.length ≤ k := by
  have := tally_joined dec B n z; rw [joined_naming G V D dec B n z] at this; exact Tally.unmap this
theorem joined_of (B : Cheaters D) (n) {o : Table G} {y} (m : y ∈ (fixed o ((model D).play G.corrupt (B.naming dec n))).support) :
    ((y.1.1.1, y.1.2), y.2) ∈ (fixed o ((model D).play G.corrupt (B.joined dec n))).support := by
  obtain ⟨⟨pub, st, sh⟩, hs, hy⟩ := mem_bind m
  rw [Model.play, Hop.fixed_bind]
  refine (PMF.mem_support_bind_iff ..).2 ⟨_, hs, ?_⟩
  dsimp only at hy ⊢
  rw [joined_naming, Common.serve_map, show ∀ {β γ : Type} (f : β → γ) (p : Prog _ _ β), f <$> p = p >>= fun a => pure (f a) from fun _ _ => rfl, Hop.fixed_bind]
  exact (PMF.mem_support_bind_iff ..).2 ⟨y, hy, (PMF.mem_support_pure_iff ..).2 rfl⟩
theorem ends_named (hG : G.Ok) (reads : Reads D dec) (hj : j ∉ G.corrupt) (B : Cheaters D) (off : B.OffZero) (n) (o : Table G) :
    ∀ y ∈ (fixed o ((model D).play G.corrupt (B.naming dec n))).support, j ∉ y.1.1.2 → (∃ x ∈ y.1.2, x.Clash o fun i => (y.2.state i).1.2.1) ∨
      (j ∈ y.1.1.1.2.2.2 → Excused j (y.2.state j).1.1 y.2.log) := fun y hy no => by
  obtain ⟨⟨pub, st, sh⟩, hs, hy⟩ := mem_bind hy
  obtain ⟨w, r, rfl, e₁, e₂, kept, -, -⟩ := setup_ends hs
  dsimp only at e₁ e₂ hy
  subst e₁ e₂
  have f₀ : Fair w j {} ((⟨⟨w.pub, G.corrupt.toList.map .corrupt⟩, fun i => (w.st i, {}), sh⟩, []) : St D) :=
    ⟨⟨rfl, fun i => by simp [Log.Corrupt], fun _ => rfl, kept⟩, ⟨nofun, fun _ _ _ _ u => by simp at u⟩, nofun, fun _ _ _ u => by simp at u⟩
  rw [naming_eq, namingCode, coordCode] at hy
  simp only [Common.serve_map, Functor.map_map] at hy
  rw [show ∀ {β γ : Type} (f : β → γ) (p : Prog _ _ β), f <$> p = p >>= fun a => pure (f a) from fun _ _ => rfl, Hop.fixed_bind] at hy
  obtain ⟨u, hu, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  cases (PMF.mem_support_pure_iff ..).1 hy
  have g : Gn w.o j (do let a ← askCorrupt {}; pure (a.key, ← lifetime dec w.pub.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {}) :
      Coordinator D _) {} ((⟨⟨w.pub, G.corrupt.toList.map .corrupt⟩, fun i => (w.st i, {}), sh⟩, []) : St D) fun _ m z => Base w z ∧ (Clashed w m ∨ Fair w j m z) :=
    Gn.bind (Gn.hear fun a z' _ fr cm => by
      have f := f₀.free fr cm
      refine Gn.bind ((life_fair (p := {}) hG reads hj ?_ n f nofun).both base_steady f.1 fun _ _ _ b u => ⟨b, u⟩)
      split_ifs with e
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at e; omega
      · omega)
  obtain ⟨tr, b, q⟩ := Wn.named B off g _ _ u hu no
  refine q.imp (fun ⟨x, a, c⟩ => ⟨x, a, ?_⟩) fun f late => by rw [b.st j]; exact f.2.2.1 late
  rw [show (fun i => (u.2.state i).1.2.1) = w.keys from funext fun i => by rw [b.st i]; rfl]; exact c
theorem lateInRun : LateInRun := fun G V D dec B n _ _ hG reads off gr hv hM =>
  (split_le hG gr hv hM le_rfl (tally_naming B n) Knocked (fun _ _ => False) fun o y m ⟨j, hj, out, late, no⟩ => .inl (by
    rcases ends_named hG reads hj B off n o y m out with c | f
    · exact c
    refine (sureApart G V D dec B n o hG reads _ (joined_of B n m)).resolve_right fun s => no (f (late.elim id fun ⟨x, mx, sx⟩ => ?_))
    exact (mem_union.1 ((s x mx).2.2.1.2 j sx).2).resolve_left hj)).trans ((add_le_add (never _) le_rfl).trans_eq (zero_add _))
theorem timelyInRun (lined : LinedBelow) (carry : Carries) : TimelyInRun := fun G V D dec B n n₀ M₀ S₀ M v hG room reads told off gr hv hM => by
  intro c
  have u := split_le (c := c) hG gr hv hM (Nat.le_add_left ..) (tally_naming B n) (fun y g => Overrun y.1.2 y.1.1 g)
    (fun _ g => Unlined g.log.pub.1 (fun i => (g.state i).2) ∧ Budget g.log) fun o y m ⟨calm, few, bad, kept, bud⟩ => by
      by_contra no
      obtain ⟨ne, lived, h⟩ := ((sure G V D dec B n o hG reads told _ (joined_of B n m) kept).resolve_right fun a => no (a.imp_right fun a => ⟨a, bud⟩) : Fine y.1.1.1)
      have sub : G.corrupt ∪ y.1.1.1.2.2.2 ⊆ G.corrupt ∪ y.1.1.2 := fun j hj => by_contra fun out => by
        have hc : j ∉ G.corrupt := fun a => out (mem_union_left _ a)
        obtain ⟨x, l, a, b, -⟩ := ((ends_named hG reads hc B off n o y m fun a => out (mem_union_right _ a)).resolve_left fun a => no (.inl a)) ((mem_union.1 hj).resolve_left hc)
        exact calm j out x _ _ l a b
      have big := ((hG.2 y.1.1.1.1.committee).2.2.resolve_left ne.ne_empty).2.1
      obtain ⟨-, h1, h2⟩ := bounded G y.1.1.1.1.committee (G.corrupt ∩ G.members y.1.1.1.1.committee) ((G.corrupt ∪ y.1.1.2) ∩ G.members y.1.1.1.1.committee) _ _ hG ne
        (inter_subset_inter subset_union_left (Subset.refl _)) inter_subset_right (by rw [inter_comm]; exact (hG.2 _).2.1)
        (by omega) (lived.life .start fun x hx => ((h x hx).2.grow sub).on (h x hx).1)
      rcases bad with e | ⟨z, e⟩
      · rw [zero_add] at h2; exact absurd h2 (not_le.2 e)
      · have := h1 z; rw [e] at this; cases this
  have w := carry lined G V _ D (B.naming dec n) n₀ M₀ S₀ M v hG room told gr hv hM
  have p (μ : ℝ) (m : 0 ≤ μ) : 0 ≤ v.collide 1 c μ := (gr.2.2 c c μ le_rfl m).2
  have e₁ (μ : ℝ) (m : 0 ≤ μ) := gr.1 c c μ μ le_rfl m le_rfl; have e₂ (μ : ℝ) (m : 0 ≤ μ) := gr.2.1 c c M μ le_rfl m
  have p₁ := p (1 / 2 ^ 384) (by positivity); have p₂ := p (1 / 2 ^ 512) (by positivity)
  have m₀ : (0 : ℝ) ≤ secrets G M / 2 ^ 512 := div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  have m₁ : (0 : ℝ) ≤ 1 / 2 ^ 384 := div_nonneg zero_le_one (pow_nonneg zero_le_two _)
  have six : (0 : ℝ) ≤ 6 := by norm_num
  have x₀ : 0 ≤ rootTerm v G c M := add_nonneg (add_nonneg (mul_nonneg six (e₁ _ m₀).2.2.1) (e₂ _ m₁).2.2.1) (e₁ _ m₁).2.2.1
  have q (a : ℝ) (k : ℕ) (h : 0 ≤ a) : 0 ≤ a / 2 ^ k := div_nonneg h (pow_nonneg zero_le_two _)
  have a₀ : 0 ≤ blameError G + addedTerm v G c M :=
    add_nonneg (add_nonneg (mul_nonneg zero_le_two (q _ _ (Nat.cast_nonneg _))) (q _ _ (Nat.cast_nonneg _)))
      (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg six (e₁ _ m₀).2.2.2) (e₂ _ m₁).2.2.2) (e₁ _ m₁).2.2.2)
        (q _ _ (mul_nonneg six (sq_nonneg _)))) p₂) (q _ _ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
  exact near_up (near_next (near_le u) w (add_nonneg p₁ p₂) x₀ a₀) (by rw [zero_add]) (le_of_eq (by ring))
theorem corrupt_unnumbered (g : Config (layered D)) : (unnumbered g).log.Corrupt = g.log.Corrupt := by
  funext i; apply propext
  simp only [Log.Corrupt, unnumbered, List.mem_map]
  constructor
  · rintro ⟨e, m, h⟩
    rcases e with ⟨_, _, _ | _, _, _⟩ | _ <;> cases h
    exact m
  · exact fun m => ⟨_, m, rfl⟩
theorem started_unnumbered (g : Config (layered D)) : (unnumbered g).log.Started = g.log.Started := by
  funext i r t; apply propext
  simp only [Log.Started, unnumbered, List.mem_map]
  constructor
  · rintro ⟨o, n, e, m, h⟩
    rcases e with ⟨_, _, _ | _, _, _⟩ | _ <;> cases h
    exact ⟨_, _, m⟩
  · exact fun ⟨o, n, m⟩ => ⟨o, n, _, m, rfl⟩
theorem map_then {Q α β γ : Type} {R : Q → Type} (f : β → γ) (p : Prog Q R α) (k : α → Prog Q R β) (k' : α → Prog Q R γ) (h : ∀ a, f <$> k a = k' a) : f <$> (p >>= k) = p >>= k' := by
  rw [_root_.map_bind]; exact congrArg _ (funext h)
theorem answer_unnumbered (x : Threshold.Move (layered D)) (g : Config (layered D)) :
    (fun y => (y.1, unnumbered y.2)) <$> (model D).answer x g = (renumber (fun _ => 0) x).serve (model D).answer (unnumbered g) := by
  rcases x with x | ⟨i, r, x | x⟩ | i | ⟨c, x⟩
  · simp only [renumber, Common.serve_call, Model.answer, Functor.map_map]
  · rw [renumber, Common.serve_call, Model.answer, Model.answer]
    swap; · nofun
    by_cases h : ¬ g.log.Corrupt i ∧ ∀ t, ¬ g.log.Started i r t
    · rw [if_pos ⟨h.1, trivial, fun _ => h.2⟩, if_pos ⟨by rw [corrupt_unnumbered]; exact h.1, trivial, fun _ => by rw [started_unnumbered]; exact h.2⟩, corrupt_unnumbered]
      exact map_then _ _ _ _ fun _ => map_then _ _ _ _ fun _ => rfl
    · rw [if_neg fun u => h ⟨u.1, u.2.2 rfl⟩, if_neg fun u => h ⟨by have := u.1; rwa [corrupt_unnumbered] at this, by have := u.2.2 rfl; rwa [started_unnumbered] at this⟩]; rfl
  · rw [renumber, Common.serve_call, Model.answer, Model.answer]
    by_cases h : ¬ g.log.Corrupt i
    · rw [if_pos ⟨h, trivial, nofun⟩, if_pos ⟨by rw [corrupt_unnumbered]; exact h, trivial, nofun⟩, corrupt_unnumbered]
      exact map_then _ _ _ _ fun _ => map_then _ _ _ _ fun _ => rfl
    · rw [if_neg fun u => h u.1, if_neg fun u => h (by have := u.1; rwa [corrupt_unnumbered] at this)]; rfl
  · rw [renumber, Common.serve_call, Model.answer, Model.answer, if_neg fun u => u.1, if_neg fun u => u.1]
    · rfl
    · nofun
  · exact x.elim
/-- The game does not read the run number of an order. -/
theorem runs_unread {α : Type} (p : Prog (Threshold.Move (layered D)) Threshold.Move.Reply α) : ∀ g : Config (layered D),
    (fun y => (y.1, unnumbered y.2)) <$> p.serve (model D).answer g = (p.via (renumber fun _ => 0)).serve (model D).answer (unnumbered g) := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw q k ih => exact fun g => congrArg (Prog.draw q) (funext fun b => ih b g)
  | ask x k ih =>
    intro g
    show (fun y => (y.1, unnumbered y.2)) <$> ((model D).answer x g >>= fun r => (k r.1).serve (model D).answer r.2) =
      Prog.serve _ (renumber (fun _ => 0) x >>= fun r => (k r).via (renumber fun _ => 0)) _
    rw [Common.serve_seq, ← answer_unnumbered, _root_.map_bind, _root_.bind_map_left]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem calls_renumber {c c' : Threshold.Move (layered D) → Bool} {f} (e : ∀ i r x, c' (.step i (f r) (.inr x)) → c (.step i r (.inr x)))
    (e' : ∀ x, (∀ i r y, x ≠ .step i r (.inr y)) → c' x → c x) (p : Prog (Threshold.Move (layered D)) Threshold.Move.Reply α) :
    ∀ q, Law.Calls c p q → Law.Calls c' (p.via (renumber f)) q := by
  have le {a b : Bool} (u : a → b) : a.toNat ≤ b.toNat := by cases a <;> cases b <;> simp_all
  induction p with
  | ret a => exact fun _ => id
  | draw q k ih => exact fun n h b m => ih b n (h b m)
  | ask x k ih =>
    intro n h
    rcases x with x | ⟨i, r, x | x⟩ | i | ⟨c₀, x⟩
    pick_goal 3
    · exact ⟨(le (e _ _ _)).trans h.1, fun y => Law.calls_mono (ih y _ (h.2 y)) (Nat.sub_le_sub_left (le (e _ _ _)) _)⟩
    all_goals exact ⟨(le (e' _ fun _ _ _ u => by cases u)).trans h.1, fun y => Law.calls_mono (ih y _ (h.2 y)) (Nat.sub_le_sub_left (le (e' _ fun _ _ _ u => by cases u)) _)⟩
theorem calls_none (p : Prog (Threshold.Move (layered D)) Threshold.Move.Reply α) : Law.Calls (fun _ => false) p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
/-- The cheaters with raised run numbers. -/
def raised (B : Cheaters D) : Cheaters D := ⟨B.σ, B.first, fun x s => (B.act x s).via (renumber (· + 1)), fun x s =>
  calls_renumber (fun _ _ y => by cases y <;> exact id) (fun _ _ => id) _ _ (B.apart x s)⟩
theorem renumber_twice (f g) (x : Threshold.Move (layered D)) : (renumber f x).via (renumber g) = renumber (g ∘ f) x := by
  rcases x with x | ⟨i, r, x | x⟩ | i | ⟨c, x⟩ <;> rfl
theorem naming_raised (B : Cheaters D) (n z) : ((raised B).naming dec n z).via (renumber fun _ => 0) = (B.naming dec n z).via (renumber fun _ => 0) := by
  rw [naming_eq, naming_eq, One.mv', One.mv', One.serve_via', One.serve_via']
  refine congrArg (fun h => Prod.fst <$> Prog.serve h _ _) (funext fun x => funext fun s => ?_)
  rcases x with x | x
  · rfl
  · show (((B.act x s).via (renumber (· + 1))) >>= _).via _ = (B.act x s >>= _).via _
    refine (One.bind_via' ..).trans (Eq.trans ?_ (One.bind_via' ..).symm)
    exact congrArg (· >>= _) ((Common.via_via ..).trans (congrArg (Prog.via · _) (funext (renumber_twice _ _))))
theorem calls_back {c : Threshold.Move (layered D) → Bool} {f} (e : ∀ i r r' x, c (.step i r (.inr x)) = c (.step i r' (.inr x)))
    (p : Prog (Threshold.Move (layered D)) Threshold.Move.Reply α) : ∀ q, Law.Calls c (p.via (renumber f)) q → Law.Calls c p q := by
  induction p with
  | ret a => exact fun _ => id
  | draw q k ih => exact fun n h b m => ih b n (h b m)
  | ask x k ih =>
    intro n h
    rcases x with x | ⟨i, r, x | x⟩ | i | ⟨c₀, x⟩
    pick_goal 3
    · have u := e i r (f r) x
      exact ⟨u ▸ h.1, fun y => ih y _ (u ▸ h.2 y)⟩
    all_goals exact ⟨h.1, fun y => ih y _ (h.2 y)⟩
theorem runZeroFree : RunZeroFree := fun G V D B => by
  refine ⟨raised B, fun j x s => calls_renumber (c := fun _ => false) (fun _ _ _ u => by obtain ⟨_, e⟩ := of_decide_eq_true u; cases e)
    (fun x n u => by obtain ⟨_, e⟩ := of_decide_eq_true u; exact (n _ _ _ e).elim) _ _ (calls_none _), fun dec n => ⟨fun z q => ⟨fun h => ?_, fun h => ?_⟩, fun P => ?_⟩⟩
  iterate 2
    refine calls_back (f := fun _ => 0) (fun _ _ _ _ => rfl) _ _ ?_
    rw [naming_raised]
    exact calls_renumber (f := fun _ => 0) (fun _ _ _ => id) (fun _ _ => id) _ _ h
  have e (A : Threshold.Adversary (layered D) (Naming G)) : (model D).game G.corrupt (fun y g => pure (P y (unnumbered g))) A =
      ((fun y => (y.1, unnumbered y.2)) <$> (model D).play G.corrupt A) >>= fun y => pure (P y.1 y.2) := by rw [bind_map_left]; rfl
  rw [Model.adv, Model.adv, e, e, Model.play, Model.play, _root_.map_bind, _root_.map_bind]
  refine congrArg (fun f => Env.Pr _ (((layered D).setup >>= f) >>= _)) (funext fun ⟨pub, st, sh⟩ => ?_)
  dsimp only
  rw [runs_unread, runs_unread, naming_raised]
open One
theorem avoids_rest (a : Foe D) : ∀ w, Avoids a → Avoids (Place.rest a w) := by
  induction a with
  | ret y => exact fun _ => id
  | draw p k ih => rintro (_ | y) h; exacts [h, ih y.1 y.2 (h _)]
  | ask x k ih => rintro (_ | y) h; exacts [h, ih y.1 y.2 (h.2 _)]
theorem avoids_seg (u : Sight G V) (a : Foe D) : Avoids a → Law.Calls (fun z => decide (∃ y, z = .step j 0 (.inr y))) (seg u a) 0 := by
  induction a with
  | ret y => exact fun _ => trivial
  | draw p k ih => exact fun h b _ => Law.calls_map.2 (ih b (h b))
  | ask x k ih =>
    intro h
    cases x with
    | inr y => trivial
    | inl x =>
      rw [One.seg, forwards]; split_ifs
      · have no : ¬ ∃ y, x = .step j 0 (.inr y) := fun ⟨y, e⟩ => h.1 j y (by rw [e])
        exact ⟨by simp [no], fun r => Law.calls_map.2 (by simpa using ih r (h.2 r))⟩
      · exact Law.calls_map.2 (ih _ (h.2 _))
theorem off_cheaters {A : Rogue D} (h : ∀ z, Avoids (A z)) : (cheaters A).OffZero := fun j u s => by
  refine Law.calls_map.2 (avoids_seg u _ ?_)
  rcases s with ⟨z, _ | y⟩
  · exact h _
  · have := avoids_rest _ y.2 (h _)
    show Avoids (later' u _)
    generalize Place.rest _ y.2 = b at this
    rcases b with _ | _ | ⟨_ | _, _⟩
    exacts [this, this, this, this.2 _]
theorem owed_noting {κ : Type} {o s a} (q : CoordCode D κ) : ∀ N l, Owed o s a q N → Owed o s a (q.serve noting l) N := by
  induction q with
  | ret y => exact fun _ _ _ => trivial
  | draw p k ih => exact fun N l h b m => ih b N l (h b m)
  | ask x k ih => cases x <;> exact fun N l h => ⟨h.1, fun r => ih r _ _ (h.2 r)⟩
theorem naming_alone {A : Rogue D} {n m v} (cap : Capped A m v) : ((v.under id (coordCalls G n)).Bounds Threshold.Move.isOracle ((cheaters A).naming dec n) ∧
    Common.Sends Threshold.Move.isOracle ((cheaters A).naming dec n) (m + coordMoves G n)) ∧ ∀ P, chanceNaming dec n A P =
      (model D).adv (.random (Oracle.law G)) G.corrupt (fun y g => pure (P y g)) ((cheaters A).naming dec n) := by
  have e : (cheaters A).naming dec n = fun z => Prod.fst <$> (namingCode dec n z).serve (beside call (fun _ => sample (unif Dig)) (cheaters A)) ⟨z, none⟩ := funext fun z => by
    rw [Cheaters.naming]
    congr 2
    funext x s
    cases x with
    | inl x => rfl
    | inr u => show _ = ((cheaters A).act u s).via call >>= _; rw [One.via_self]; refine congrArg (_ >>= ·) (funext fun y => ?_); unfold salting; cases u.2.salt <;> rfl
  rw [e]
  refine ⟨One.passed (H := namingCode dec n) (n := n) direct_joined ⟨fun z => .map _ (owed_noting _ _ _ (small_code.1 z)), fun z => .map _ (owed_noting _ _ _ (small_code.2 z))⟩
    cap.1 cap.gains.2, fun P => ?_⟩
  rw [chanceNaming, adv_eq', adv_eq']
  exact pads_chance _ _ _ _ (run_pads (H := namingCode dec n) A call fun _ => sample (unif Dig))
theorem lateInRunAlone (h : LateInRun) : LateInRunAlone := fun G V D dec n A m v ok rd av cap => by
  obtain ⟨⟨u, s⟩, e⟩ := naming_alone (dec := dec) (n := n) cap
  intro c
  rw [e]
  exact (h G V D dec (cheaters A) n _ _ ok rd (off_cheaters av) (cap.gains.1.under _) u s).trans_eq (by simp only [c, Gains.under, id, one_mul])
theorem timelyInRunAlone (h : TimelyInRun) : TimelyInRunAlone := fun G V D dec n A n₀ M₀ S₀ m v ok room rd rp cap av => by
  obtain ⟨⟨u, s⟩, e⟩ := naming_alone (dec := dec) (n := n) cap
  have := h G V D dec (cheaters A) n n₀ M₀ S₀ _ _ ok room rd rp (off_cheaters av) (cap.gains.1.under _) u s
  rw [e]
  simpa only [rootTerm, addedTerm, Gains.under, id, one_mul] using this
end MoulinMajority.Sealed.Identify.Sure
