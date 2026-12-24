import MoulinHelped.Adaptive.Counted.Witness.Walk
/-! # A forger that gives a false reply to a move does not follow the reduction -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Counted.Witness
open Classical Shared.Games Moulin.Proof Common Cost
open Cost.Data (code)
variable {G : Setup} {I Q α I' Q' α' β : Type} {R : Q → Type} {R' : Q' → Type} {u : Bytes}

/-- The program begins with the call z. -/
def Head (z : Q) (p : Prog Q R α) : Prop := ∃ k, p = .ask z k
section
variable (L : Layer I R α I' R' α') (A : I → Prog Q R α) {i j s x z}
/-- The layer passes on the first call of A. -/
theorem Head.first (e : L.first i = .ret (j, s)) (h : Head x (A j)) (h' : Head (.inl z) (L.host x s)) : Head z (L.run A i) := by
  obtain ⟨k, a⟩ := h
  obtain ⟨_, b⟩ := h'
  unfold Layer.run
  rw [e]
  show Head z (aside _ ((A j).serve L.host s >>= _))
  rw [a]
  show Head z (aside _ ((L.host x s >>= fun r => (k r.1).serve L.host r.2) >>= _))
  rw [b]; exact ⟨_, rfl⟩
/-- The layer answers the first call of A by itself. -/
theorem run_answered {k r s'} (e : L.first i = .ret (j, s)) (a : A j = .ask x k) (b : L.host x s = .ret (r, s')) :
    L.run A i = ({ L with first := fun _ => .ret (j, s') } : Layer I R α I' R' α').run (fun _ => k r) i := by
  unfold Layer.run
  rw [e]
  show aside _ ((A j).serve L.host s >>= _) = _
  rw [a]
  show aside _ ((L.host x s >>= fun r => (k r.1).serve L.host r.2) >>= _) = _
  rw [b]; rfl
end
abbrev flag (u : Bytes) : (z : Bytes) → Bool → PMF (Hash z × Bool) := fun z s => .pure (0, s || decide (z = u))
theorem flag_stays : ∀ p : Prog Bytes Hash β, ∀ r ∈ (lawWith (flag u) p true).support, r.2 = true
  | .ret a, r, h => by simp [lawWith] at h; simp [h]
  | .draw l k, r, h => let ⟨b, _, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; flag_stays (k b) r h
  | .ask x k, r, h => by simp only [lawWith, PMF.pure_bind, Bool.true_or] at h; exact flag_stays _ r h
theorem Head.flags {p : Prog Bytes Hash β} (h : Head u p) : ∀ r ∈ (lawWith (flag u) p false).support, r.2 = true := by
  obtain ⟨k, rfl⟩ := h
  simpa only [lawWith, PMF.pure_bind, decide_true, Bool.or_true] using flag_stays (k 0)
/-- The named forger calls H at u after its first draw. -/
theorem named_asks (all κ i) (r : Cast G) (u u' : Bytes) : asks u (forgerFalls G all κ ((front G Win).run (peeker r u u')) i) = 1 := by
  obtain ⟨k, e, hk⟩ : ∃ k, trim all <$> (front G Win).run (peeker r u u') () = .ask (.move (.online (.peek 0 r.read))) k ∧
      Head (Act.move (.online (.ora (.h (if stepped .other = stepped .other then u else u'))))) (k Step.other) := ⟨_, rfl, _, rfl⟩
  rw [if_pos rfl] at hk
  generalize (front G Win).run (peeker r u u') = B at e
  have a : Head (IdealSigner.Call.ora (.h u)) ((simulatorFalls G).run (fun i => trim all <$> B i) ()) :=
    (congrArg (Head _) (run_answered (simulatorFalls G) _ rfl e rfl)).mpr (.first _ _ rfl hk ⟨_, rfl⟩)
  have b : Head (IdealSigner.Call.ora (.h u)) (seenFrom G all κ B ()) := .first _ _ rfl a ⟨_, rfl⟩
  unfold forgerFalls MoulinMajority.KeyOnly.forger
  generalize seenFrom G all κ B = C at b
  refine (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun z hz => ?_
  obtain ⟨ω, -, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
  have c : Head (Reduction.Ask.hashCall u) ((KeyOnly.toCoreAt G.caps ω).run C i.1.2) := .first _ _ rfl b ⟨_, rfl⟩
  exact Head.flags (.first _ _ rfl c ⟨_, rfl⟩) z hz
/-- It passes each call of H on, and answers each move with 0. -/
def liar : Reduction := ⟨.pair (.num 0) (.num 0), .comp .ask (.comp .snd .fst), .pair (.num 0) (.num 0), .num 0⟩
theorem liar_runs (E) (r : Cast G) (u u' : Bytes) (i) :
    ∃ o, runs E (peeker r u u') liar Instance Hash (Bytes × Sig) i = .ask u' fun _ => .ret o := by
  let L : Layer Unit (Call.Reply (G := G)) Win Instance Hash (Bytes × Sig) := liar.layer E Call.isOra
  have c : Codes Bytes (code u') := ⟨_, rfl⟩
  have d : L.host (.peek 0 r) (.num 0) = .ret (Val.num 0, Val.num 0) :=
    congrArg (fun v => Prog.ret (v, Val.num 0)) (@Function.leftInverse_invFun _ _ ⟨Val.num 0⟩ _ ((apart G).1.2.1 (.peek 0 r)) (Val.num 0))
  have e : ∃ f : Out → Out, L.host (.h u') (.num 0) = .ask (.inl c.choose) fun a => .ret (f a, Val.num 0) := ⟨_, by
    show _ <$> Prog.bind (dite (Codes Bytes (code u')) _ _) _ = _
    erw [dif_pos c]; rfl⟩
  obtain ⟨f, e⟩ := e
  rw [show c.choose = u' from (apart G).2.1.2.1 c.choose_spec] at e
  refine ⟨Cost.decode (.num 0), (run_answered L _ rfl rfl d).trans ?_⟩
  rw [if_neg nofun]
  show aside _ ((L.host (.h u') (.num 0) >>= _) >>= _) = _
  rw [e]; rfl
attribute [local irreducible] forgerFalls signerFalls runs lawWith spent in
theorem relays : Relays := ⟨fun G r u u' x => ⟨fun a b t => ⟨fun _ => ⟨a, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩, fun _ =>
    ⟨⟨by simp [Call.Tidy, t], fun _ => ⟨by simp [Call.Tidy], fun _ => trivial⟩⟩, le_rfl, fun _ => ⟨le_rfl, fun _ => out_small.trans (by omega)⟩⟩⟩,
    rfl, fun y E c F pre S h κ hκ all i =>
    (named_asks all κ i r u u').ge.trans ((h κ hκ i).1 all Bool (flag u) false (fun _ _ r _ => (sizes.2.1 r.1).trans_le (by norm_num)) _)⟩,
  liar, by simp [liar, Reduction.size, Code.size], fun G E r u u' i ne => by
    obtain ⟨o, e⟩ := liar_runs E r u u' i
    simp [e, asks, lawWith, ne.symm]⟩
end MoulinHelped.Adaptive.Counted.Witness
