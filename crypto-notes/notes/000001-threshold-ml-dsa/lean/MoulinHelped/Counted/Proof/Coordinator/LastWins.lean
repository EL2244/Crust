import Cost.Proof.SoundBase
import MoulinHelped.Counted.Proof.Coordinator.LastFiled
import MoulinHelped.Counted.Proof.Programs.GameServe
open Cost MoulinMajority MoulinHelped.Approvals MoulinHelped.OnBytes
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Cheaters
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common MoulinHelped.Counted.Programs
open Cost.Data (code)
open Moulin.Proof.Box (Ora X)
open MoulinHelped.OnBytes (Aim End lost)
open MoulinHelped.Approvals (Report Grant)
variable {G : Setup}
variable {α γ : Type} {k : Kit G} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n β π : ℕ}
variable {δ : ENNReal} {f : ℕ}

theorem exOra {z : Ora} (h : Ev E v z (sized b) c m) (e : b ≤ big β) :
    _root_.Cost.Ex E δ (oraPort β f) v (call z) (oraReply z) (.comp .ask c) (m + b + f + 1) :=
  Ex.askAt h ⟨fun _ u => ⟨⟨congrArg _ u.1, (u.1 ▸ u.2).trans e⟩, u.2, le_rfl⟩⟩ ⟨fun _ _ => id⟩
theorem exVerify {pk : PK} {y : Bytes} {σ : Sig} (h : Ev E v (pk, y, σ) (_root_.Cost.both pkey (_root_.Cost.both (sized β) (sized β))) c m) :
    _root_.Cost.Ex E δ (oraPort β f) v (verify hash pk y σ) (sized 2)
                  (viaCode (.comp Box.verify_made.code c) (.num 0) (.comp .ask (.pair (.num 0) .snd))) (m + 2 ^ 37 + 2 ^ 9 * β + 4 * f) := by
  have H : Via E δ (oraPort β f) v hash (Box.hashPort (β + 2 ^ 14) (β + 2 ^ 14 + f + 20)) (.num 0) (.comp .ask (.pair (.num 0) .snd)) 1 :=
    Box.via_hash (x := ()) (r := any) (n := β + 2 ^ 14 + f + 13) ⟨_, _, rfl, trivial, le_rfl⟩ le_rfl fun t _ y l =>
      (exOra (z := .h y) (b := β + 2 ^ 14 + 2) (m := 3) ⟨_, _, rfl, ⟨rfl, by change 1 + (code y).size + 1 ≤ _; omega⟩, le_rfl⟩
        (by unfold big; omega)).mono (fun o _ u => ⟨u.1, u.1 ▸ Small.out (α := Out) o⟩) (by omega)
  exact (Box.via_verify hash pk y σ ▸ Box.hashed h fun w => Box.verify_made.spec E δ _ _ β (pk, y, σ) w le_rfl).mono (fun _ _ => id) (by omega)
theorem pk_made : Made (2 ^ 13) fun g => ∀ E (key : KeyInfo) (A : Mat) u w, record key u → sized (2 ^ 18) A w →
    Ev E (pair u w) (key.pk A) pkey g (2 ^ 25) :=
  ⟨_, fun E key A u w h h' => by
    have : Has record key u := ⟨h⟩
    have g := ev_pair (E := E) (v := pair u w) (ev key.rho) (ev_pair ((ev_snd h').comp fun _ q => _root_.Cost.loadMat_made.spec E A _ q.1)
      (((Box.loadVec (ev key.t)).as fun _ p => Sub.out (r' := vec 6) _ _ p).comp (high_made.spec E _)))
    exact (g.as (e' := key.pk A) (r' := pkey) fun _ => id).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem evOr {p p' : Prop} (h : Ev E v p (sized a) c m) (h' : Ev E v p' (sized b) c' m') :
    Ev E v (p ∨ p') (sized 2) (.ite c (.num 1) c') (m + m' + 3) := Ev.le inferInstance (by omega)
def Unopened (d : Approvals.Hosts G) (s : State G) (of : ℕ) (y : Bytes) : Prop :=
  ∀ x ∈ s.sessions, x.1 = of → x.2.2.1 = y → ∃ j ∈ x.2.1.task.signers \ G.corrupt, (j, y) ∉ d.opened
theorem unopened_made (k : Kit G) : Made (2 ^ 13) fun g => ∀ E β π [Lends E G k β π] n (d : Approvals.Hosts G) (s : State G) of y u w a t,
    n < 2 ^ 300 → logs β n d u → state β n s w → cnt of a → sized β y t →
    Ev E (pair (pair (pair u w) a) t) (Unopened d s of y) (sized 2) g (n * (2 ^ 22 + 2 ^ 20 + 930 * π) + 2 ^ 8) :=
  ⟨_, fun E β π L n d s of y u w a t e h h' p q => by
    have : Has (logs β n) d u := ⟨h⟩; have : Has (state β n) s w := ⟨h'⟩; have : Has cnt of a := ⟨p⟩; have : Has (sized β) y t := ⟨q⟩
    have := L.large
    have g₀ := mapOf (E := E) (v := pair (pair (pair u w) a) t) (f := id) (s := sized (301 + β + 1)) (d := 2 ^ 10) (ev d.opened)
      (fun z => codePair (h := ev z.a.1) (h' := ev z.a.2)) e (by omega)
    rw [List.map_id] at g₀
    have g := (membersOf (d := 2 ^ 11 + 2 * π) g₀ e (by omega)).keep fun x hx =>
      have : Has asSet d.opened x := ⟨hx⟩
      allOf (p := fun x => ¬ x.1 = of ∨ ¬ x.2.2.1 = y ∨ ¬ ∀ j ∈ (x.2.1.task.signers \ G.corrupt).sort (· ≤ ·), (j, y) ∈ d.opened)
        (d := 2 ^ 22 + 2 ^ 19 + 2 ^ 18 + 920 * π) (ev s.sessions) (fun z =>
          evOr (evNot (ev (z.a.1 = of))) (evOr (evNot (ev (z.a.2.2.1 = y))) (evNot
            (allOf (p := fun j => (j, y) ∈ d.opened) (d := 2 ^ 10 + 2 * π) (ev ((z.a.2.1.task.signers \ G.corrupt).sort (· ≤ ·)))
            (fun j => evMem (h := Var.out E) (h' := codePair (h := ev j.a) (h' := ev y))) (by norm_num) (by omega))))) e (by omega)
    refine (g.test (forall₂_congr fun x _ => ?_)).le (by ring_nf; omega)
    simp only [← imp_iff_not_or, mem_sort]; push Not; rfl, Sized.out.trans (by decide +kernel)⟩
theorem unapproved_made (k : Kit G) : Made (2 ^ 18) fun g => ∀ E β π [Lends E G k β π] δ f n (d : Approvals.Hosts G) (s : State G)
    (x : ℕ × Bytes × Sig) y u w t, n < 2 ^ 300 → logs β n d u → state β n s w → sized β x t →
    _root_.Cost.Ex E δ (oraPort β f) (pair (pair u w) t) (unapproved (x, y, d) s) (sized 2) g
                  (2 ^ 38 + 2 ^ 10 * π + 5 * f + n * (2 ^ 22 + 2 ^ 20 + 930 * π)) :=
  ⟨_, fun E β π L δ f n d s x y u w t e h h' p => by
    have : Has (logs β n) d u := ⟨h⟩; have : Has (state β n) s w := ⟨h'⟩; have : Has (sized β) x t := ⟨p⟩
    have := L.large
    have M {v c₀ c₁ c₂ c₃ m₀ m₁ m₂ m₃ of y} (h₀ : Ev E v d (logs β n) c₀ m₀) (h₁ : Ev E v s (state β n) c₁ m₁) (h₂ : Ev E v of cnt c₂ m₂)
        (h₃ : Ev E v y (sized β) c₃ m₃) := (((h₀.two h₁).two h₂).two h₃).comp fun _ ⟨_, x, e₀, ⟨_, a, e', ⟨u, w, e'', p, p'⟩, q⟩, q'⟩ =>
      e₀ ▸ e' ▸ e'' ▸ (unopened_made k).spec E β π n d s of y u w a x e p p' q q'
    have g := Ex.caseOption (δ := δ) (J := oraPort β f) (fun o : Option (Party G × KeyInfo × Vals) => o.elim (pure false) fun z =>
        call (Ora.a z.2.1.rho) >>= fun A => verify hash (z.2.1.pk A) x.2.1 x.2.2 >>= fun ok => pure (decide (ok ∧ Unopened d s z.2.1.keyNo x.2.1)))
      (use2 (v := pair (pair u w) t) (ev s.stored) (ev x.1) fun a b p q => (recAt_made G).spec E β s.stored x.1 a b p q (h'.1.2.trans_lt e))
      (Chain.Ex.done (ev false)) fun z =>
      Chain.Ex.next (exOra (z := .a z.a.2.1.rho) (b := 2 + 258 + 1) ((codePair (h := ev 1) (h' := ev z.a.2.1.rho)).as fun _ => id)
        (by unfold big; omega)) fun A a hA =>
      Chain.Ex.next (exVerify (ev_pair (use2 (ev z.a.2.1) (ev_snd hA) (pk_made.spec E _ A)) (ev_pair (ev x.2.1) (ev x.2.2)))) fun ok b hb =>
      have : Has (sized 2) ok b := ⟨hb⟩
      Chain.Ex.done (((ev ok).andThen fun _ => M (ev d) (ev s) (ev z.a.2.1.keyNo) (ev x.2.1)).bool decide_eq_true_iff)
    refine (Ex.alike (congrArg₂ Alike (congrArg (Option.elim _ _) (funext fun z => congrArg (Prog.bind _) (funext fun A =>
      congrArg (Prog.bind _) (funext fun ok => congrArg Prog.ret (decide_eq_decide.2 Iff.rfl))))) rfl |>.mpr (.refl _)) g
      (by exact congrArg₂ Covers (congrArg (Option.elim _ _) (funext fun z => congrArg (Prog.bind _) (funext fun A =>
      congrArg (Prog.bind _) (funext fun ok => congrArg Prog.ret (decide_eq_decide.2 Iff.rfl))))) rfl |>.mpr (.refl _))).mono (fun _ _ => id) ?_
    clear g M; omega, Sized.out.trans (by decide +kernel)⟩

def forgedOf : Win → Option (ℕ × Bytes × Sig) | .forged no y σ => some (no, y, σ) | _ => none
theorem ev_forgedOf {o : Win} (h : sized b o w) : Ev E w (forgedOf o) (maybe (sized b)) (.ite .fst (.num 0) (.pair (.num 1) .snd)) 6 := by
  obtain ⟨rfl, h⟩ := h
  cases o
  · exact ⟨_, _, run_else (m := 1) (n := 4) rfl rfl, ⟨rfl, rfl, (le_pair h).2⟩, by decide⟩
  · exact ⟨_, _, run_then (x := num 1) (m := 1) (n := 1) rfl (by simp) rfl, rfl, by decide⟩
  · exact ⟨_, _, run_then (x := num 2) (m := 1) (n := 1) rfl (by simp) rfl, rfl, by decide⟩
  · exact ⟨_, _, run_then (x := num 3) (m := 1) (n := 1) rfl (by simp) rfl, rfl, by decide⟩
theorem wins_inl (u : Bool × Win) (d : Approvals.Hosts G) (s : State G) (o : Win) : outputWins u d s (.inl o) = adversaryWins false o s >>= fun a =>
    (a || ·) <$> (forgedOf o).elim (pure false) fun x => unapproved (x, u, d) s := by
  cases o
  · exact bind_bind ..
  all_goals exact (Sim.bind_ret _).symm.trans (congrArg (Prog.bind _) (funext fun a => congrArg Prog.ret (Bool.or_false a).symm))
theorem winsWin_made (k : Kit G) : Made (2 ^ 21) fun g => ∀ E β π [Lends E G k β π] δ f n (d : Approvals.Hosts G) (s : State G) y o u w t,
    n < 2 ^ 299 → logs β n d u → state β n s w → sized β o t → _root_.Cost.Ex E δ (oraPort β f) (pair (pair u w) t) (outputWins y d s (.inl o)) (sized 2) g
      (2 ^ 41 + (2 ^ 20 + 2 ^ 10) * π + 21 * f + n * (164 * 2 ^ 38 + 2 ^ 23 + 1670 * π)) :=
  ⟨_, fun E β π L δ f n d s y o u w t e h h' p => by
    have : Has (logs β n) d u := ⟨h⟩; have : Has (state β n) s w := ⟨h'⟩; have : Has (sized β) o t := ⟨p⟩
    have g := Chain.Ex.next (k := fun a => (a || ·) <$> (forgedOf o).elim (pure false) fun x => unapproved (x, y, d) s) (r' := sized 2)
      (exUse2 (v := pair (pair u w) t) (ev o) (ev s) fun a b => (verdict_made k false).spec E β π δ f n o s a b e) fun a b hb =>
      have : Has (sized 2) a b := ⟨hb⟩
      Chain.Ex.next (Ex.caseOption (fun x : Option (ℕ × Bytes × Sig) => x.elim (pure false) fun x => unapproved (x, y, d) s)
        ((ev o).comp fun _ => ev_forgedOf) (Chain.Ex.done (ev false)) fun z => exUse2 ((ev d).two (ev s)) (ev z.a) fun _ t ⟨u, w, e₀, p, p'⟩ =>
          e₀ ▸ (unapproved_made k).spec E β π δ f n d s z.a y u w t (by omega) p p') fun a' b' hb' =>
        have : Has (sized 2) a' b' := ⟨hb'⟩
        Chain.Ex.done (ev (a || a'))
    rw [wins_inl]
    exact g.mono (fun _ _ => id) (by ring_nf; omega), Sized.out.trans (by decide +kernel)⟩
theorem winsFile_made (k : Kit G) : Made (2 ^ 14) fun g => ∀ E β π [Lends E G k β π] n (d : Approvals.Hosts G) (s : State G) (y : Bool)
    (o : ℕ × File) u w a t, n < 2 ^ 300 → logs β n d u → state β n s w → sized 2 y a → sized β o t →
    Ev E (pair (pair (pair u w) a) t) (y ∧ ∃ x ∈ s.stored[o.1]?, Uncertified d s o.2.1 x.2.1) (sized 2) g (2 ^ 28 + 4 * π + n * (2 ^ 21 + 8 * π)) :=
  ⟨_, fun E β π L n d s y o u w a t e h h' p q => by
    have : Has (logs β n) d u := ⟨h⟩; have : Has (state β n) s w := ⟨h'⟩; have : Has (sized 2) y a := ⟨p⟩; have : Has (sized β) o t := ⟨q⟩
    have := L.large
    have g := (ev (y = true)).andThen (E := E) (v := pair (pair (pair u w) a) t) fun _ =>
      Ev.caseOption (fun x : Option (Party G × KeyInfo × Vals) => x.elim False fun x => Uncertified d s o.2.1 x.2.1)
        (use2 (ev s.stored) (ev o.1) fun a b p q => (recAt_made G).spec E β s.stored o.1 a b p q (h'.1.2.trans_lt e)) (ev False) fun z =>
        ((((ev d).two (ev s)).two (ev o.2.1)).two (ev z.a.2.1)).comp fun _ ⟨_, x, e₀, ⟨_, a, e', ⟨u, w, e'', p, p'⟩, q⟩, q'⟩ =>
          e₀ ▸ e' ▸ e'' ▸ (uncertified_made k).spec E β π n d s _ _ u w a x e p p' q q'
    exact (g.test (by cases s.stored[o.1]? <;> simp)).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem winsBeside_made (k : Kit G) : Made (2 ^ 14) fun g => ∀ E β π [Lends E G k β π] n (d : Approvals.Hosts G) (s : State G) (y : Bool)
    (o : ℕ × Report × File) u w a t, n < 2 ^ 300 → logs β n d u → state β n s w → sized 2 y a → sized β o t →
    Ev E (pair (pair (pair u w) a) t) (y ∧ ∃ x ∈ s.stored[o.1]?, Untrusted d s o.2.1 o.2.2.1 x.1 x.2.1) (sized 2) g
      (2 ^ 20 + 12 * π + n * (2 ^ 21 + 8 * π)) :=
  ⟨_, fun E β π L n d s y o u w a t e h h' p q => by
    have : Has (logs β n) d u := ⟨h⟩; have : Has (state β n) s w := ⟨h'⟩; have : Has (sized 2) y a := ⟨p⟩; have : Has (sized β) o t := ⟨q⟩
    have := L.large
    have g := (ev (y = true)).andThen (E := E) (v := pair (pair (pair u w) a) t) fun _ =>
      Ev.caseOption (fun x : Option (Party G × KeyInfo × Vals) => x.elim False fun x => Untrusted d s o.2.1 o.2.2.1 x.1 x.2.1)
        (use2 (ev s.stored) (ev o.1) fun a b p q => (recAt_made G).spec E β s.stored o.1 a b p q (h'.1.2.trans_lt e)) (ev False) fun z =>
        (((((ev d).two (ev s)).two (ev o.2.1)).two (ev o.2.2.1)).two (ev z.a)).comp
          fun _ ⟨_, x, e₀, ⟨_, a', e₁, ⟨_, a, e', ⟨u, w, e'', p, p'⟩, q⟩, q₁⟩, q'⟩ =>
          e₀ ▸ e₁ ▸ e' ▸ e'' ▸ (untrusted_made k).spec E β π n d s _ _ _ u w a a' x e p p' q q₁ q'
    exact (g.test (by cases s.stored[o.1]? <;> simp)).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem split_sum [Data α] [Data γ] {o : α ⊕ γ} (u : Val) (h : sized b o u) :
    (∃ x, o = .inl x ∧ u.fst = num 0 ∧ sized b x u.snd) ∨ ∃ y, o = .inr y ∧ u.fst = num 1 ∧ sized b y u.snd := by
  obtain ⟨rfl, h⟩ := h
  cases o; exacts [.inl ⟨_, rfl, rfl, rfl, (le_pair h).2⟩, .inr ⟨_, rfl, rfl, rfl, (le_pair h).2⟩]
theorem wins_made (k : Kit G) : Made (2 ^ 21 + 2 ^ 16) fun g => ∀ E β π [Lends E G k β π] δ f n (d : Approvals.Hosts G) (s : State G)
    (y : Bool × Win) o u w a t, n < 2 ^ 299 → logs β n d u → state β n s w → sized 2 y.1 a → sized β o t →
    _root_.Cost.Ex E δ (oraPort β f) (pair (pair (pair u w) a) t) (outputWins y d s o) (sized 2) g
                  (2 ^ 42 + (2 ^ 20 + 2 ^ 10) * π + 21 * f + n * (164 * 2 ^ 38 + 2 ^ 23 + 1670 * π)) :=
  ⟨_, fun E β π L δ f n d s y o u w a t e h h' p q => by
    have : Has (logs β n) d u := ⟨h⟩; have : Has (state β n) s w := ⟨h'⟩; have : Has (sized 2) y.1 a := ⟨p⟩
    have g := Ex.caseTag (δ := δ) (J := oraPort β f) .inl .inr (outputWins y d s) (ev_snd (E := E) (v := pair (pair u w) a) q) split_sum
      (fun z => exUse2 ((ev d).two (ev s)) (ev z.a) fun _ t ⟨u, w, e₀, p, p'⟩ => e₀ ▸ (winsWin_made k).spec E β π δ f n d s y z.a u w t e p p')
      fun z => Ex.caseTag .inl .inr (fun o => outputWins y d s (.inr o)) (ev_snd z.ok) split_sum
        (fun x => Chain.Ex.done ((((((ev d).two (ev s)).two (ev y.1 (h := Var.out E))).two (ev x.a)).comp
          fun _ ⟨_, t, e₀, ⟨_, a, e', ⟨u, w, e'', p, p'⟩, q⟩, q'⟩ => e₀ ▸ e' ▸ e'' ▸
            (winsFile_made k).spec E β π n d s y.1 x.a u w a t (by omega) p p' q q').bool decide_eq_true_iff))
        fun x => Chain.Ex.done ((((((ev d).two (ev s)).two (ev y.1 (h := Var.out E))).two (ev x.a)).comp
          fun _ ⟨_, t, e₀, ⟨_, a, e', ⟨u, w, e'', p, p'⟩, q⟩, q'⟩ => e₀ ▸ e' ▸ e'' ▸
            (winsBeside_made k).spec E β π n d s y.1 x.a u w a t (by omega) p p' q q').bool decide_eq_true_iff)
    exact g.mono (fun _ _ => id) (by ring_nf; omega), Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Counted.Cheaters
