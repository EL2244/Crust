import NilasRoot.Proof.FlurryCalls
import NilasRoot.Proof.Roots
import NilasRoot.Proof.Quantum
import Common.Ladder.Proof.Older
/-! # Flurry's game as a leaf -/
noncomputable section
namespace NilasRoot.FlurryLeaf
open Classical Function Finset Common Flurry Flurry.Setup Flurry.Strong
variable {Z Q σ τ α β : Type} {V : Z → Type} {R : Q → Type} {n : ℕ} {G : Setting} {I : SigScheme Bytes fun _ => Out}
  {K : Kem Bytes (fun _ => Out) PairKey} {w : ℕ} (S : Strings G K)

theorem bytes_injective : Injective Fields.bytes := by
  rintro ⟨h, k, t, a, b⟩ ⟨h', k', t', a', b'⟩ e
  simp only [Fields.bytes, List.append_assoc] at e
  obtain ⟨x, e'⟩ := List.append_inj e (a.trans a'.symm)
  obtain ⟨y, z⟩ := List.append_inj e' (b.trans b'.symm)
  subst x y z; rfl
theorem noDraw_each {f : Fin n → Prog Q R α} (h : ∀ i, NoDraw (f i)) : NoDraw (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact noDraw_bind (h 0) fun _ => noDraw_bind (ih fun i => h i.succ) fun _ => trivial
theorem noDraw_vouches (h : ∀ k m s, NoDraw (I.verify k m s)) (c : Vouched G I) : NoDraw (each G.N fun j =>
    if j ∈ c.V then onH (G := G) (I.verify (c.vk j) (S.vouch c.h c.r) (c.vouches j)) else pure True) :=
  noDraw_each fun j => by
    split_ifs
    exacts [noDraw_via (h ..) fun _ _ => trivial, trivial]
theorem noDraw_check (h : ∀ k m s, NoDraw (I.verify k m s)) (c : Vouched G I) : NoDraw (testVouches S c) := by
  unfold testVouches; split_ifs
  exacts [noDraw_bind (noDraw_vouches S h c) fun _ => trivial, trivial]

/-! ## The game's test of the certificate, once the table decides each vouch -/
theorem decides_bind {T : Tab V} {p : Prog Z V α} {k : α → Prog Z V β} {b} :
    Decides T (p >>= k) b ↔ ∃ a, Decides T p a ∧ Decides T (k a) b := by
  induction p with
  | ret a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, e, h⟩ => (show a = _ from e) ▸ h⟩
  | draw μ f ih => exact ⟨False.elim, fun ⟨_, e, _⟩ => e⟩
  | ask z f ih => exact ⟨fun ⟨v, e, h⟩ => let ⟨a, x, y⟩ := (ih v).1 h; ⟨a, ⟨v, e, x⟩, y⟩,
      fun ⟨a, ⟨v, e, x⟩, y⟩ => ⟨v, e, (ih v).2 ⟨a, x, y⟩⟩⟩
theorem decides_each {T : Tab V} {f : Fin n → Prog Z V α} {v} (h : Decides T (each n f) v) (i) : Decides T (f i) (v i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨a, x, h⟩ := decides_bind.1 h
    obtain ⟨u, y, rfl⟩ := decides_bind.1 h
    exact Fin.cases x (ih y) i
/-- The act passes under the host, on values that the table holds, and keeps `J` and the host's state. -/
def Passing (T : Tab V) (H : (x : Q) → τ → Prog Z V (R x × τ)) (t : τ) (J : σ → Prop) (p : Act σ R α) : Prop :=
  ∀ d, J d → ∃ a d', J d' ∧ Decides T ((p.run d : Prog Q R _).serve H t) ((some a, d'), t)
theorem Passing.bind {T : Tab V} {H : (x : Q) → τ → Prog Z V (R x × τ)} {t J} {p : Act σ R α} {f : α → Act σ R β}
    (h : Passing T H t J p) (g : ∀ a, Passing T H t J (f a)) : Passing T H t J (p >>= f) := fun d j =>
  let ⟨a, d', j', x⟩ := h d j; let ⟨b, d'', j'', y⟩ := g a d' j'
  ⟨b, d'', j'', (serve_bind H (p.run d) _ t).symm ▸ decides_bind.2 ⟨_, x, y⟩⟩
theorem Passing.each {T : Tab V} {H : (x : Q) → τ → Prog Z V (R x × τ)} {t J} {f : Fin n → Act σ R α}
    (h : ∀ i, Passing T H t J (f i)) : Passing T H t J (each n f) := by
  induction n with
  | zero => exact fun d j => ⟨_, d, j, rfl⟩
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ d j => ⟨_, d, j, rfl⟩
theorem passing_vouch {T} (k : Lasting G I K) (t) {vk : Party G → I.PK} {i m s} {ok : Prop}
    (x : Decides T (onH (G := G) (I.verify (vk i) m s)) ok) (y : ok) :
    Passing T (parties k) t (fun d : Setup.Desk G I K => d.vk = vk) (Setup.passes i m s) := by
  rintro d rfl
  refine ⟨(), { d with passed := (i, m, s) :: d.passed }, rfl, ?_⟩
  show Decides T (Prog.serve _ ((_ <$> Prog.via _ (I.verify (d.vk i) m s)) >>= _) t) _
  rw [serve_bind, serve_map, serve_via _ _ hashH t fun _ => rfl, Functor.map_map, bind_map_left]
  refine decides_bind.2 ⟨ok, x, ?_⟩
  simp only [test, if_pos y]; rfl
theorem each_state {f : Fin n → StateT σ (Prog Q R) α} {g : Fin n → Prog Q R α} (e : ∀ i s, f i s = (·, s) <$> g i) (s : σ) :
    each n f s = (·, s) <$> each n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show f 0 s >>= (fun r => each n (fun i => f i.succ) r.2 >>= fun v => pure ((Fin.cons r.1 v.1 : Fin (n + 1) → α), v.2)) = _ <$> (g 0 >>= _)
    rw [e, bind_map_left, _root_.map_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [ih fun i => e i.succ, bind_map_left, _root_.map_bind]; rfl

/-! ## The law -/
/-- The end of Flurry's game: the certificate, the signatures and the count. -/
def ending (k : Lasting G I K) (o : Setup.Output G I w) (d : Setup.Desk G I K) (s : Mem G × Secrets G) : Both G Prop :=
  ((certified S o).run d).serve (parties k) s >>= fun r =>
    readingAll (real k.a.2) k.a.2 (fun _ ok _ m _ => Wins (o.f, r.1.1.isSome, r.1.2) ok m) k.a.1 o.f r.2.2 >>= fun x =>
      pure (x.1 r.2.1 x.2)
/-- The last step, for a certificate whose keys agree with the list's at every place. -/
theorem last_le_all (nd : ∀ k m s, NoDraw (I.verify k m s)) (k d s) (c : Vouched G I) (m : Signed w) (T) :
    Ladder.win (ans (sharedH.sum (labels G)).ν) (testVouches S c >>= fun o => o.elim (pure False) fun f =>
      testSigned k.a f m >>= fun ok => pure (ok ∧ d.h = some c.h ∧ d.vk = c.vk ∧
        (complete (s : Mem G × Secrets G).1 c.r m.msg).encard < m.m)) T ≤
    Ladder.win (ans (sharedH.sum (labels G)).ν) (ending S k ⟨⟨c.r, m.pk, m.msg, m.m, m.few, m.sig⟩, c.V, c.vouches⟩ d s) T := by
  have zero (p : Both G Prop) (h : Leaves Not p) (T x) : Ladder.win (ans (sharedH.sum (labels G)).ν) p T ≤ x :=
    (Ladder.win_eq_zero _ (leaves_support h _ _)).trans_le zero_le
  unfold testVouches; split_ifs with h
  swap
  · exact zero _ id ..
  rw [LawfulMonad.bind_assoc, win_lazy _ (ending ..), ← lazy_drop _ (each G.N fun j =>
    if j ∈ c.V then onH (G := G) (I.verify (c.vk j) (S.vouch c.h c.r) (c.vouches j)) else pure True), ← win_lazy]
  refine Ladder.win_bind_mono _ _ _ fun vs hv => ?_
  have D := decides_each (decides_run _ (noDraw_vouches S nd c) T vs hv)
  rw [LawfulMonad.pure_bind]
  split_ifs with v
  swap
  · exact zero _ id ..
  by_cases e : d.h = some c.h ∧ d.vk = c.vk
  swap
  · refine zero _ (leaves_bind (leaves_true (testSigned ..)) fun _ _ => ?_) ..
    exact fun x => e ⟨x.2.1, x.2.2.1⟩
  obtain ⟨_, d', -, y⟩ := (Passing.each (T := vs.2) (H := parties k) (t := s) (J := fun d : Setup.Desk G I K => d.vk = c.vk) (f := fun j =>
      if j ∈ c.V then Setup.passes j (S.vouch c.h c.r) (c.vouches j) else pure ()) (fun j => by
    have := D j
    split_ifs at this ⊢
    exacts [passing_vouch k s this (v j), fun d j => ⟨_, d, j, rfl⟩])).bind (f := fun _ => pure ())
      (fun _ d j => ⟨_, d, j, rfl⟩) d e.2
  have y' : Decides vs.2 (((certified S ⟨⟨c.r, m.pk, m.msg, m.m, m.few, m.sig⟩, c.V, c.vouches⟩).run d).serve (parties k) s)
      ((some (), d'), s) := by
    show Decides _ (Prog.serve _ ((need d.h >>= _ : Act _ _ Unit).run d) s) _
    rw [e.1]
    show Decides _ (Prog.serve _ ((test _ >>= _ : Act _ _ Unit).run d) s) _
    rw [test, if_pos h.2]; exact y
  rw [ending, win_lazy _ (Prog.serve _ _ _ >>= _), y'.lazy, ← win_lazy, Option.elim_some, testSigned, LawfulMonad.bind_assoc]
  show _ ≤ Ladder.win _ ((each m.m (fun i => verify (real k.a.2).callH m.pk m.msg (m.sig i)) s.2 >>= _) >>= _) _
  rw [each_state (f := fun i => verify (real k.a.2).callH m.pk m.msg (m.sig i)) (g := fun i => verify hashH m.pk m.msg (m.sig i))
    fun _ _ => rfl, bind_map_left, LawfulMonad.bind_assoc]
  refine Ladder.win_bind_mono _ _ _ fun ok _ => ?_
  show _ ≤ Ladder.win _ ((each m.m (fun i => recompute (real k.a.2).callH m.pk m.msg (m.sig i)) s.2 >>= _) >>= _) _
  rw [each_state (f := fun i => recompute (real k.a.2).callH m.pk m.msg (m.sig i))
    (g := fun i => recompute hashH m.pk m.msg (m.sig i)) fun _ _ => rfl, bind_map_left, LawfulMonad.bind_assoc,
    win_lazy _ (each _ _ >>= _)]
  refine le_of_le_of_eq (win_le_pure _ (p := pure _) ?_ _ ok.2) ((win_lazy ..).trans (congrArg (· True) (lazy_const ..).symm))
  exact fun x => ⟨rfl, x.1, x.2.2.2⟩
theorem same_test (c : Vouched G I) (vk : Party G → I.PK) (e : ∀ j ∈ c.V, vk j = c.vk j) :
    testVouches S c = testVouches S { c with vk := vk } := by
  unfold testVouches
  have : (fun i => if i ∈ c.V then onH (G := G) (I.verify (vk i) (S.vouch c.h c.r) (c.vouches i)) else pure True) =
      fun i => if i ∈ c.V then onH (G := G) (I.verify (c.vk i) (S.vouch c.h c.r) (c.vouches i)) else pure True := by
    funext i; split_ifs with hi
    · rw [e i hi]
    · rfl
  simp only [this]
/-- The last step: agreement with the list's keys at the makers that vouch is enough. -/
theorem last_le (nd : ∀ k m s, NoDraw (I.verify k m s)) (k d s) (c : Vouched G I) (m : Signed w) (T) :
    Ladder.win (ans (sharedH.sum (labels G)).ν) (testVouches S c >>= fun o => o.elim (pure False) fun f =>
      testSigned k.a f m >>= fun ok => pure (ok ∧ (leaf I w S).unapproved c f m (k, d, s))) T ≤
    Ladder.win (ans (sharedH.sum (labels G)).ν) (ending S k ⟨⟨c.r, m.pk, m.msg, m.m, m.few, m.sig⟩, c.V, c.vouches⟩ d s) T := by
  by_cases e : ∀ j ∈ c.V, d.vk j = c.vk j
  · refine le_of_eq_of_le ?_ (last_le_all S nd k d s { c with vk := d.vk } m T)
    rw [same_test S c d.vk e]
    simp only [eq_true e]
  · refine (Ladder.win_eq_zero _ (leaves_support (P := Not) (leaves_bind (leaves_true _) ?_) _ _)).trans_le zero_le
    rintro (_ | f) -
    · exact id
    · exact leaves_bind (leaves_true _) fun _ _ y => e y.2.2.1
def moveOf : (sharedH.sum (labels G)).Z ⊕ (leaf I w S).Q → Setup.Move G I K
  | .inl (.inl y) => .core (.h y) | .inl (.inr x) => .core (.g x) | .inr x => x.1
def replyOf : (x : (sharedH.sum (labels G)).Z ⊕ (leaf I w S).Q) → (moveOf S x).Reply →
    Two (sharedH.sum (labels G)).V (leaf I w S).R x
  | .inl (.inl _) => fun r : Option Out => r.getD 0 | .inl (.inr x) => (·.getD x.law.support_nonempty.some) | .inr _ => id
theorem asFlurry_eq (B : (leaf I w S).Adversary _) : asFlurry S B = fun i => (fun (c, s) =>
    ⟨⟨c.r, s.pk, s.msg, s.m, s.few, s.sig⟩, c.V, c.vouches⟩) <$> (B i).via fun x => replyOf S x <$> call (moveOf S x) :=
  funext fun i => congrArg (fun g => _ <$> (B i).via g) (funext fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl)
/-- Flurry's game as one program on both hashes. -/
theorem chance_eq (𝒜 : Setup.Adversary G I K w) : Setup.chance S 𝒜 = (lazy (sharedH.sum (labels G)).ν (lasting I K >>= fun k =>
    (𝒜 (k.a, fun i => (k.id i).1, fun i => (k.kem i).1)).serve
      (nest (fun x => (host S False (fun i => (k.kem i).1) k.own x).run) (parties k))
      (⟨none, fun i => (k.id i).1, fun _ _ => none, ∅, [], []⟩, .empty, ⟨Mem.named, 0, 0, 0⟩) >>= fun r =>
        ending S k r.1 r.2.1 r.2.2) (fun _ => none) True).toReal := by
  rw [Setup.chance, Ladder.olderForms.1]
  refine ((pr_lazy (fun _ => unif Out) _).trans (congrArg _ (win_lazy ..))).trans ?_
  refine congrArg (fun p : PMF Prop => (p True).toReal) (Eq.symm ?_)
  rw [show (sharedH.sum (labels G)).ν = laws (fun _ => unif Out) GIn.law from funext fun | .inl _ => rfl | .inr _ => rfl,
    show (fun _ => none : Tab (sharedH.sum (labels G)).V) = tabs (fun _ => none) fun _ => none from
      funext fun | .inl _ => rfl | .inr _ => rfl, ← lazy_keeps]
  refine congrArg (lazy _ · _) ?_
  simp only [lasting, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  rw [serve_bind, show onH (G := G) (each G.N fun _ => I.keygen) = lift _ from rfl, keeps_lift, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun id => ?_)
  rw [serve_bind, show onH (G := G) (each G.N fun _ => K.keygen) = lift _ from rfl, keeps_lift, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun kem => congrArg (Prog.draw _) (funext fun own => ?_))
  refine congrArg (fun p => Prod.fst <$> Prog.serve (keeps GIn.law) p fun _ => none) (congrArg (Prog.draw _) (funext fun a => ?_))
  have low {γ} (p : Both G γ) (f) (e : ∀ x, f x = call x) : p.via f = p := by rw [funext e]; exact via_call p
  show (Prog.serve _ _ _ >>= _) = Prog.serve _ (front _ _ _ _ _ _ a) _ >>= _
  refine Eq.symm ((congrArg₂ Bind.bind (congrArg (Prog.serve · _ _) (a₂ := parties ⟨a, id, kem, own⟩) ?_)
    (funext fun r => congrArg (· >>= _) (low _ _ ?_))).trans (Eq.symm ?_))
  · funext x s
    rcases x with x | x
    · refine low _ _ ?_
      rintro (_ | _) <;> rfl
    · rfl
  · rintro (_ | _) <;> rfl
  rw [front, serve_bind, serve_serve, bind_map_left, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun r => ?_)
  show _ = Prog.serve _ ((certified S r.1).run r.2.1 >>= _) _ >>= _
  rw [serve_bind, LawfulMonad.bind_assoc]; rfl
theorem hash_call (k : Lasting G I K) (g) (x : Call G) (h : x.isHash) (f : x.Reply → α) :
    (fun r => (r.1, k, r.2)) <$> (f <$> call (R := Setup.Move.Reply) (.core x)).serve
      (nest (fun x => (host S False (fun i => (k.kem i).1) k.own x).run) (parties k)) g =
    (fun r => (f r.1, k, g)) <$> parties k (.inl x) g.2 := by
  have e : (host (I := I) S False (fun i => (k.kem i).1) k.own (.core x)).run g.1 = (Setup.below x).run g.1 := by
    cases x <;> first | exact absurd h Bool.false_ne_true | skip
    all_goals
      show (test True >>= _ : Act _ _ _).run g.1 = _
      rw [test, if_pos trivial]; rfl
  show _ <$> (nest _ _ (Setup.Move.core x) g >>= _) = _
  rw [nest, e]
  cases x <;> first | exact absurd h Bool.false_ne_true | rfl
theorem forge_le (nd : ∀ k m s, NoDraw (I.verify k m s)) (B : (leaf I w S).Adversary _) :
    (leaf I w S).forge B ≤ Setup.chance S (asFlurry S B) := by
  rw [chance_eq, Leaf.forge, Challenger.adv, pr_lazy, ← win_lazy]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (Ladder.win_le_one ..)) ?_
  show Ladder.win _ ((_ <$> lasting I K) >>= _) _ ≤ _
  rw [bind_map_left]
  refine Ladder.win_bind_mono _ _ _ fun k _ => ?_
  rw [asFlurry, serve_map, bind_map_left, serve_route,
    serve_image (fun g : Setup.Desk G I K × Mem G × Secrets G => (k.1, g)) (H := (leaf I w S).answer), bind_map_left]
  · exact Ladder.win_bind_mono _ _ _ fun r _ => last_le S nd ..
  · rintro ((y | x) | x) g
    · exact (hash_call S k.1 g (.h y) rfl fun r : Option Out => r.getD 0).symm
    · exact (hash_call S k.1 g (.g x) rfl fun r : Option x.Ans => r.getD x.law.support_nonempty.some).symm
    show _ = _ <$> (nest _ _ x.1 g >>= pure)
    rw [bind_pure, nest, Functor.map_map]; rfl

/-! ## The counts -/
variable {qI : ℕ} (hI : Bounded I K qI)
include hI
theorem calls_check (c : Vouched G I) : (testVouches S c).Calls (fun _ => true) (G.N * qI) := by
  unfold testVouches; split_ifs
  · refine Prog.Calls.bind_le (b := 0) (Prog.Calls.each (a := qI) fun j => .ite ?_ trivial) (fun _ => trivial) le_rfl
    exact (Prog.Calls.via (k := 1) (fun _ => .call_one _) (hI.2.2.1 ..).1).mono (by simp)
  · trivial
theorem works (all c) : (leaf I w S).Works all c (work G qI) := by
  have up {γ} {p : P γ} {a} (h : p.Calls (fun _ => true) a) : (onH (G := G) p).Calls c a :=
    (Prog.Calls.via (k := 1) (fun _ => .call_one _) h).mono (by simp)
  have any {γ} {p : Both G γ} (h : p.Calls c (work G qI)) : Within all c p (work G qI) := by
    have := ends_of_all h (leaves_true p)
    cases all
    exacts [within_iff.2 this.weak, within_iff.2 this]
  refine ⟨fun _ => True, any (Prog.Calls.map ?_), fun x s _ => any (Prog.Calls.map ?_)⟩
  · exact (up (.each fun _ => hI.1)).bind_le (fun _ => (up (.each fun _ => hI.2.2.2.1)).bind (b := 0) fun _ _ _ => trivial)
      (by unfold work; nlinarith [Nat.zero_le (G.N ^ 2 * qI)])
  let cls : Fin 4 → Call G ⊕ Setup.Ext G K → Bool := ![Sum.elim (!·.isHash) fun _ => false, Sum.elim (·.isHash) fun _ => false,
    Sum.elim (fun _ => false) fun | .sign .. => true | _ => false, Sum.elim (fun _ => false) fun | .sign .. => false | _ => true]
  refine (Prog.Calls.serve_sum univ cls ![2 * G.N + 8, 1, qI, qI + 1] (m := ![2, G.N * qI, G.N ^ 2 + 1, G.N ^ 2]) ?_ (fun i _ => ?_) _).mono
    (by simp [Fin.sum_univ_four, work]; nlinarith)
  · rintro (y | y) t
    · exact ((Costs.step _ y).1 t).mono (by cases e : y.isHash <;> simp [Fin.sum_univ_four, cls, e])
    · refine Prog.Calls.map ?_
      cases y
      · exact (up (hI.2.1 ..)).bind_le (b := 0) (fun _ => trivial) (by simp [Fin.sum_univ_four, cls])
      · exact (up (hI.2.2.2.2.1 _)).bind_le (b := 1) (fun _ => (Prog.Calls.call_one _).map) (by simp [Fin.sum_univ_four, cls])
      · exact (up (hI.2.2.2.2.2 ..).1).bind_le (b := 1) (fun _ => .call_one _) (by simp [Fin.sum_univ_four, cls])
  · fin_cases i
    · exact ((Costs.host (a := 1) (b := 0) (c := 0) (d := 0) hI (fun _ _ => Bool.toNat_le _) (fun _ => le_rfl) (fun _ _ => le_rfl)
        (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) S _ _ x.1 x.2).1 _).mono (by simp)
    · exact ((Costs.host (a := 0) (b := 1) (c := 0) (d := 0) hI (fun _ h => by simp [cls, h]) (fun _ => le_rfl) (fun _ _ => le_rfl)
        (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) S _ _ x.1 x.2).1 _).mono (by simp)
    · exact ((Costs.host (a := 0) (b := 0) (c := 1) (d := 0) hI (fun _ _ => le_rfl) (fun _ => le_rfl) (fun _ _ => le_rfl)
        (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) S _ _ x.1 x.2).1 _).mono (by simp)
    · exact ((Costs.host (a := 0) (b := 0) (c := 0) (d := 1) hI (fun _ _ => le_rfl) (fun _ => le_rfl) (fun _ _ => le_rfl)
        (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) S _ _ x.1 x.2).1 _).mono (by simp)
omit hI
theorem leafWins : LeafWins := fun _ _ _ S _ _ hI => forge_le S fun k m s => (hI.2.2.1 k m s).2
theorem approver_ends (hI : Bounded I K qI) (Z₀ root holds) (i x) (c : Vouched G I) (m) :
    Ends true (fun _ => true) (approves (Y := join I w S Z₀ root holds) i x c m) (G.N * qI) fun _ => True := by
  unfold approves; split_ifs
  · refine Ends.bind (b := 0) (ends_of_all (calls_check S hI c) (leaves_true _)) ?_
    rintro (_ | f) - <;> trivial
  · trivial
theorem joinFits : JoinFits := by
  intro G I K S w qI hI Z₀ root holds
  have nd (k m s) : NoDraw (I.verify k m s) := (hI.2.2.1 k m s).2
  refine ⟨plainFormat _ _ _ _ _ _ _ _ bytes_injective (noDraw_check S nd), fun all own w₀ h => ⟨h, works S hI .., fun i x c m => ?_⟩⟩
  cases all
  exacts [within_iff.2 (approver_ends S hI Z₀ root holds i x c m).weak, within_iff.2 (approver_ends S hI Z₀ root holds i x c m)]
theorem adds : Adds := fun G I K S w qI hI Z₀ root holds A =>
  (composes _ (joinFits G I K S w qI hI Z₀ root holds).1 A).trans (add_le_add_right (leafWins G I K S w qI hI _) _)
theorem mark_moveOf (x : (sharedH.sum (labels G)).Z ⊕ (leaf I w S).Q) : (moveOf (I := I) (w := w) S x).isHash = x.isLeft := by
  rcases x with (_ | _) | x
  exacts [rfl, rfl, by simpa [moveOf] using x.2]
theorem counted : Counted := by
  intro G I K S w qI hI Z₀ root holds A N qD v w₀ ⟨J, f₀, h₀⟩ hA
  simp only [within_iff] at f₀ h₀
  have moves (p : Setup.Move G I K → Bool) (h₁ : ∀ y, p (.core (.h y)) = false) (h₂ : ∀ y, p (.core (.g y)) = false) (k)
      (h : ∀ i, (A i).Calls (Move.toLeaf (Y := join I w S Z₀ root holds) fun x => p x.1) k) (i) : (reduced S A i).Calls p k := by
    show (asFlurry S _ i).Calls p k
    rw [asFlurry_eq]
    refine (Ends.onAll (P := fun _ => True) (((within_iff.1 ((counts (join I w S Z₀ root holds) _ _ _ A true).2.2 _ k
      (fun i => ⟨h i, leaves_true _⟩) i)).via ?_).map fun _ h => h)).1
    rintro ((y | y) | x)
    exacts [⟨(congrArg _ (h₁ y)).le, fun _ => trivial⟩, ⟨(congrArg _ (h₂ y)).le, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩]
  refine ⟨fun i => ⟨moves _ (fun _ => rfl) (fun _ => rfl) N (fun i => (hA i).1.of_le ?_) i,
    moves _ (fun _ => rfl) (fun _ => rfl) qD (hA · |>.2.1) i, moves _ (fun _ => rfl) (fun _ => rfl) v (hA · |>.2.2) i⟩,
    fun q hq i => ?_, fun hW q hq i => ?_, fun r hr => ?_⟩
  · rintro (z | x | x | x) h
    · simp [Move.toLeaf] at h
    · simp [Move.toLeaf] at h
    · rfl
    · simp [Move.toLeaf] at h
  · have costs : (join I w S Z₀ root holds).Costs false w₀ (work G qI) (G.N * qI) :=
      ⟨⟨J, within_iff.2 f₀.weak, fun x s j => within_iff.2 (h₀ x s j).weak⟩, works S hI .., fun i x c m =>
        within_iff.2 (approver_ends S hI Z₀ root holds i x c m).weak⟩
    have hN (i) : Within false Sum.isRight (A i) N := within_iff.2 (ends_of_all ((hA i).1.of_le
      (by rintro (_ | _) <;> simp)) (leaves_true _)).weak
    have below := within_iff.1 (((counts (join I w S Z₀ root holds) _ Prod.fst (fun o _ => o.2) A false).1 w₀ (work G qI) (G.N * qI) q N costs
      fun i => ⟨within_iff.2 (ends_of_calls (hq i)), hN i⟩).2 i)
    show Law.Calls _ (asFlurry S _ i) _
    rw [asFlurry_eq]
    refine Ends.calls ((below.via (c' := Setup.Move.isHash) fun x => ?_).map (P' := fun _ => True) fun _ _ => trivial)
    exact ⟨(congrArg _ (mark_moveOf S x)).le, fun _ => trivial⟩
  · have costs : (join I w S Z₀ root holds).Costs true w₀ (work G qI) (G.N * qI) :=
      ⟨hW, works S hI .., fun i x c m => within_iff.2 (approver_ends S hI Z₀ root holds i x c m)⟩
    have below := within_iff.1 (((counts (join I w S Z₀ root holds) _ Prod.fst (fun o _ => o.2) A true).1 w₀ (work G qI)
      (G.N * qI) q N costs fun i => ⟨⟨hq i, leaves_true _⟩, ⟨(hA i).1, leaves_true _⟩⟩).2 i)
    show (asFlurry S _ i).Calls _ _
    rw [asFlurry_eq]
    refine (Ends.onAll ((below.via (c' := Setup.Move.isHash) fun x => ?_).map (P' := fun _ => True) fun _ _ => trivial)).1
    exact ⟨(congrArg _ (mark_moveOf S x)).le, fun _ => trivial⟩
  obtain ⟨j, t⟩ := root.start
  obtain ⟨i, -⟩ := (leaf I w S).start
  have hN : Sends Sum.isLeft A N := fun i => ((hA i).1.of_le (by rintro (_ | _) <;> simp)).law
  show Rules.Bounds _ _ (asFlurry S _)
  rw [asFlurry_eq]
  exact (bounds_renamed (moveOf S) (replyOf S) _ (mark_moveOf S) _).2 _ (Hop.rulesPass _ _ _ _ _ _ _ _ _ _ _ _ (profile_leaf _ _)
    ⟨(⟨(j, i), []⟩, t)⟩ A r _ ((Hop.Pass.owns _ _ _ _ _ _ _ _ _ _ _ A N hN).1 _ _ (steps_leaf _ _ (own := false)
      (fun i x c m => (approver_ends S hI Z₀ root holds i x c m).weak) f₀ h₀)) hr)
theorem underRoot : UnderRoot := ⟨leafWins, joinFits, adds, counted⟩
end NilasRoot.FlurryLeaf
