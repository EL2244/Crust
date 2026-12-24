import Common.Hops.Proof.LawComp
import MoulinMajority.Adaptive.Counted.Witness.Shapes
import MoulinMajority.Adaptive.Counted.Witness.Walk
import MoulinMajority.Adaptive.OnBytes.Counted.Witness.Shows
import MoulinMajority.Adaptive.OnBytes.Witness.Falls
/-! # A forger that refuses a fall does not follow the reduction -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Counted.Witness
open Classical Shared.Games Moulin.Proof Common Cost
open Cost.Data (code)
open MoulinMajority.Adaptive.Counted (Instance)
open MoulinMajority.Adaptive.Counted.Witness (nat_size out_small)
open MoulinMajority.Adaptive.OnBytes.Witness (fall_yes mem_places)
open scoped MoulinMajority.Adaptive.Counted
variable {G : Setup} {I Q α I' Q' α' β σ : Type} {R : Q → Type} {R' : Q' → Type} {u u' : Bytes}

/-- After draws and calls that skip marks, whatever their replies, the program makes the call z. -/
def Leads (skip : Q → Prop) (z : Q) : Prog Q R α → Prop
  | .ret _ => False | .draw _ k => ∀ b, Leads skip z (k b) | .ask x k => x = z ∨ skip x ∧ ∀ r, Leads skip z (k r)
theorem Leads.map {skip : Q → Prop} {z} (f : α → β) : ∀ {p : Prog Q R α}, Leads skip z p → Leads skip z (f <$> p)
  | .draw .., h => fun b => (h b).map f
  | .ask .., h => h.imp_right fun h => ⟨h.1, fun r => (h.2 r).map f⟩
/-- A layer that answers the marked calls by itself and passes z on as z'. -/
theorem Leads.run (L : Layer I R α I' R' α') {A : I → Prog Q R α} {skip z z' i j s₀} {B : L.σ → Prop} (e : L.first i = .ret (j, s₀)) (b : B s₀)
    (quiet : ∀ x s, skip x → B s → ∃ r, L.host x s = .ret r ∧ B r.2) (pass : ∀ s, B s → ∃ k, L.host z s = .ask (.inl z') k) (h : Leads skip z (A j)) :
    Leads (fun _ => False) z' (L.run A i) := by
  unfold Layer.run
  rw [e]
  show Leads _ _ (aside _ ((A j).serve L.host s₀ >>= _))
  clear e
  generalize A j = p at h
  induction p generalizing s₀ with
  | ret => exact h.elim
  | draw _ _ ih => exact fun a => ih a b (h a)
  | ask x k ih =>
    show Leads _ _ (aside _ ((L.host x s₀ >>= fun r => (k r.1).serve L.host r.2) >>= _))
    obtain rfl | ⟨m, h⟩ := h
    · obtain ⟨_, e⟩ := pass s₀ b
      rw [e]; exact .inl rfl
    · obtain ⟨r, e, b⟩ := quiet x s₀ m b
      rw [e]; exact ih r.1 b (h _)
abbrev flag (u : Bytes) : (z : Bytes) → Bool → PMF (Hash z × Bool) := fun z s => .pure (0, s || decide (z = u))
theorem flag_stays : ∀ p : Prog Bytes Hash β, ∀ r ∈ (lawWith (flag u) p true).support, r.2 = true
  | .ret a, r, h => by simp [lawWith] at h; simp [h]
  | .draw l k, r, h => let ⟨b, _, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; flag_stays (k b) r h
  | .ask x k, r, h => by simp only [lawWith, PMF.pure_bind, Bool.true_or] at h; exact flag_stays _ r h
theorem Leads.flags : ∀ {p : Prog Bytes Hash β}, Leads (fun _ => False) u p → ∀ r ∈ (lawWith (flag u) p false).support, r.2 = true
  | .draw _ _, h, r, m => let ⟨b, _, m⟩ := (PMF.mem_support_bind_iff _ _ _).1 m; (h b).flags r m
  | .ask _ k, .inl e, r, m => flag_stays (k 0) r (by simpa only [lawWith, PMF.pure_bind, e, decide_true, Bool.or_true] using m)

variable {k : Kit G} {h : Party G}
theorem wire_checker (p : k.places h = {h}) (b : G.Bears {h}) (pk) : (wire k Win).run (onWire (checker k h u u')) pk =
    .ask (.fall h [h] ∅ []) fun y => .ask (.ora (.h (if (k.K.gen y.1.seed).1 = pk h then u else u'))) fun _ => .ret (.shareModQ 0 0) := by
  show aside _ (((fallHost k h { pk := pk }).via _ >>= _) >>= _) = _
  rw [fall_yes k _ h ⟨mem_places.1 (p ▸ Finset.mem_singleton_self h), Finset.notMem_empty h, by rwa [p]⟩, p, Finset.sort_singleton]
  refine congrArg (Prog.ask _) (funext fun y => congrArg (fun v => Prog.ask (Vault.ora (.h v)) fun _ => .ret _) ?_)
  simp only [decode_faithful, Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left', shows.1 G y]
theorem relayed {f : (Party G → Bytes) → Dig → Bytes} (e : ∀ x : Party G → Dig, f (fun h => (k.K.gen (x h)).1) (x h) = u) (o : α) :
    Leads (· matches .fall _) (Act.move (.online (.ora (.h u)))) (((vault true _ α).comp (relay k α)).run (fun pk =>
      .ask (.fall h [h] ∅ []) fun y => .ask (.ora (.h (f pk y.1.seed))) fun _ => .ret o) ()) := by
  rw [Hop.run_comp]
  show Leads _ _ ((relay k α).run (fun pk => .ask (.inl (.fall h)) fun _ => .ask (.inr (.fall h [] [])) fun l =>
    .ask (.inl (.move (.online (.ora (.h (f pk l.seed)))))) fun _ => .ret o) ())
  intro x
  refine .inr ⟨rfl, fun _ => ?_⟩
  exact .inl (congrArg (fun v => Act.move (.online (.ora (.h v)))) (e x))
/-- The named forger calls H at u after its draws. -/
theorem named_asks (p : k.places h = {h}) (b : G.Bears {h}) (all κ i) :
    asks u (forgerFalls G all κ (reduced (k := k) (onWire (checker k h u u'))) i) = 1 := by
  have a : Leads (· matches .fall _) (Act.move (.online (.ora (.h u)))) (reduced (k := k) (onWire (checker k h u u')) ()) := by
    rw [reduced, Hop.run_comp, funext (wire_checker p b)]
    exact relayed (f := fun pk s => if (k.K.gen s).1 = pk h then u else u') (fun _ => if_pos rfl) _
  generalize reduced _ = B at a
  have c : Leads _ (IdealSigner.Call.ora (.h u)) (seenFrom G all κ B ()) :=
    .run _ (B := fun _ => True) rfl trivial nofun (fun _ _ => ⟨_, rfl⟩) (.run _ (B := fun _ => True) rfl trivial
      (by rintro (_ | _) s ⟨⟩ -; exact ⟨_, rfl, trivial⟩) (fun _ _ => ⟨_, rfl⟩) (a.map _))
  unfold forgerFalls MoulinMajority.KeyOnly.forger
  generalize seenFrom G all κ B = C at c
  refine (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Leads.flags fun ω => ?_)
  exact .run _ rfl rfl nofun (by rintro _ rfl; exact ⟨_, rfl⟩)
    (.run (KeyOnly.toCoreAt G.caps ω) (z' := Reduction.Ask.hashCall u) rfl rfl nofun (by rintro _ rfl; exact ⟨_, rfl⟩) c)
/-- It passes each call of H on, and answers each move with 0. -/
def liar : Reduction := ⟨.pair (.num 0) (.num 0), .comp .ask (.comp .snd .fst), .pair (.num 0) (.num 0), .num 0⟩
theorem liar_runs (E i) : ∃ o, runs E (checker k h u u') liar Instance Hash (Bytes × Sig) i = .ask u' fun _ => .ret o := by
  let L : Layer (Party G → Bytes) (Call.Reply (G := G)) Win Instance Hash (Bytes × Sig) := liar.layer E Call.isOra
  have c : Codes Bytes (code u') := ⟨_, rfl⟩
  have d : L.host (.fall h) (.num 0) = .ret (Val.num 0, Val.num 0) :=
    congrArg (fun v => Prog.ret (v, Val.num 0)) (@Function.leftInverse_invFun _ _ ⟨Val.num 0⟩ (code (α := Val)) (fun _ _ e => e) (Val.num 0))
  obtain ⟨f, e⟩ : ∃ f : Out → Out, L.host (.h u') (.num 0) = .ask (.inl c.choose) fun a => .ret (f a, Val.num 0) := ⟨_, by
    show _ <$> Prog.bind (dite (Codes Bytes (code u')) _ _) _ = _
    erw [dif_pos c]; rfl⟩
  rw [show c.choose = u' from code_inj c.choose_spec] at e
  refine ⟨Cost.decode (.num 0), ?_⟩
  show aside _ ((L.host (.fall h) (.num 0) >>= _) >>= _) = _
  rw [d]
  show aside _ ((L.host (.h (ite (∃ y ∈ (Cost.decode (code (none : Option Val)) : Option Val), _) _ _)) (.num 0) >>= _) >>= _) = _
  erw [if_neg fun ⟨_, m, _⟩ => Option.some_ne_none _ (m.symm.trans (decode_faithful none))]
  rw [e]; rfl
attribute [local irreducible] forgerFalls signerFalls runs lawWith spent in
theorem relays : Relays := ⟨fun G k h u u' x p b => ⟨fun n a c =>
    have s : ¬ x.B < (code (Call.fall h)).size := by
      have := nat_size (h.2.trans n); have := nat_size (n := 15) (k := 4) (by decide)
      show ¬ x.B < (code 15).size + (code h.val).size + 1; omega
    ⟨fun _ => ⟨a, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩, fun _ =>
      ⟨⟨by simp [s], fun _ => ⟨by simp [Call.isOra, Call.kind], fun _ => trivial⟩⟩, le_rfl, fun _ => ⟨le_rfl, fun _ => out_small.trans (by omega)⟩⟩⟩,
    fun y η E c F pre S f κ hκ all i => (named_asks p b all κ i).ge.trans ((f κ hκ i).1 all Bool (flag u) false
      (fun _ _ r _ => (Adaptive.Counted.Witness.sizes.2.1 r.1).trans_le (by norm_num)) _)⟩,
  liar, by simp [liar, Reduction.size, Code.size], fun G k E h u u' i ne => by
    obtain ⟨o, e⟩ := liar_runs (k := k) (h := h) (u := u) (u' := u') E i
    simp [e, asks, lawWith, ne.symm]⟩
end MoulinMajority.Adaptive.OnBytes.Counted.Witness
