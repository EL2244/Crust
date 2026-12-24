-- Counterpart under static corruption: `MoulinHelped.Proof.LinkHideLayer`.
import MoulinHelped.Proof.KemSeedTool
import MoulinHelped.Adaptive.OnBytes.Proof.LinkHideRest
open Common Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Hide
open MoulinMajority.Linking.Hide
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss
variable {G : Setup} {β : Type}

abbrev Rest := Bytes × Bytes
abbrev Hd (M : ℕ) := Fin M × Bool
abbrev may (M : ℕ) : Hd M → Rest → Prop := fun _ x => x.1 ≠ label "audit"
abbrev KReply (M : ℕ) : Keyed.Call Common.Dig (may M) → Type := Keyed.Call.Reply (N := Common.Dig) (fun _ : Rest => Stream) (may M)
abbrev Kp (M : ℕ) := Prog (Keyed.Call Common.Dig (may M) ⊕ (Cell ⊕ Names)) (Two (KReply M) (Two Cell.Ans Names.Ans))
variable {M : ℕ}
def side (p : Lv β) : Kp M β := p.via fun z => .ask (.inr z) .ret
def Led (y : Bytes) : Prop := ∃ n : Common.Dig, encode [List.ofFn n] <+: y
abbrev runAt (x : ℕ × Bytes) : Cell ⊕ Names := .inl (.own (1, x.1, label "run", x.2))
/-- With tail set, the cell of a run key is read whenever its name is. -/
def extra (tail : Bool) (s : HiddenStore G) (c : ℕ) : Kp M Unit :=
  ((s.made.find? (·.2 = c)).filter fun _ => tail).elim (pure ()) fun x => .ask (.inr (runAt x.1)) fun _ => .ret ()
variable [NeZero M] (tail : Bool)
def boxG (w y : Bytes) : Kp M Stream := if h : Led y then .ask (.inl (.ask h.choose (w, y.drop 67))) .ret else side (pub (.g w y))
def boxed (s : HiddenStore G) : (x : Svc) → Kp M x.Reply
  | .g w y => (srcAt s w y).elim (boxG w y) fun n => side (cells (s.own (3, n.1, w, n.2)))
  | .at c w y ok => extra tail s c >>= fun _ => .ask (.inl (.eval (.ofNat M c, false) (w, y) ok)) .ret
  | .show c => extra tail s c >>= fun _ => .ask (.inl (.show (.ofNat M c, false))) fun n => .ret (List.ofFn n)
variable (k : Kit G)
def rest (x : SecretCall G) (σ : HiddenStore G × Log) (hs : Heads) : Kp M (x.Reply × HiddenStore G × Log) :=
  (op σ.1 x).elim (side ((noted k (level k 5) x σ).via (lift hs))) fun p => (·, σ) <$> p.via (boxed tail σ.1)
def host : (x : SecretCall G) → (HiddenStore G × Log) × Heads → Kp M (x.Reply × (HiddenStore G × Log) × Heads)
  | .fall h .., σ => (fun r => (r.1, (r.2.1, σ.1.2), σ.2 ++ r.2.2)) <$> (fallS σ.1.1 h).via (boxed tail σ.1.1)
  | x, σ => (fun r => (r.1, r.2, σ.2)) <$> rest tail k x σ.1 σ.2
theorem host_rest {x : SecretCall G} (h : ¬ IsFall x) (σ) : host (M := M) tail k x σ = (fun r => (r.1, r.2, σ.2)) <$> rest tail k x σ.1 σ.2 := by
  cases x <;> first | rfl | exact (h trivial).elim
variable (M) in
def layer : Layer (Party G → Bytes) (SecretCall.Reply (G := G)) Bool Unit (KReply M) Bool where
  σ := (HiddenStore G × Log) × Heads
  Z := Cell ⊕ Names
  V := Two Cell.Ans Names.Ans
  ν := laws Cell.law Names.law
  first _ := (fun r => (r.1, r.2, [])) <$> begin k
  host := host tail k
  last b σ := pure (Log.verdict b σ.1)
omit [NeZero M] in
theorem weigh_own (s : HiddenStore G) (hs : Heads) (x : Place) (n : ℕ) :
    Weigh KemSeed.isAsk n (side (M := M) ((cells (s.own x)).via (lift hs))) (max n 1) ∧ Weigh KemSeed.isAsk n (side (M := M) (cells (s.own x))) (max n 1) := by
  have one (y : Place) {γ : Type} (f : Stream → γ) : Weigh KemSeed.isAsk n (side (M := M) (lift hs (.inl (.own y)) >>= fun u => pure (f u))) (max n 1) := by
    rw [lift]; cases (hs.lookup (y.2.1, y.2.2.2)).filter fun _ => isRun y <;> exact ⟨le_max_right .., fun _ => trivial⟩
  unfold HiddenStore.own
  split
  exacts [⟨one _ _, le_max_right .., fun _ => trivial⟩, ⟨⟨le_max_right .., fun _ => trivial⟩, le_max_right .., fun _ => trivial⟩,
    ⟨⟨le_max_right .., fun _ => trivial⟩, le_max_right .., fun _ => trivial⟩, ⟨one _ _, le_max_right .., fun _ => trivial⟩,
    ⟨one _ _, le_max_right .., fun _ => trivial⟩]
theorem profile : (layer M tail k).Profile Sec.isOra KemSeed.isAsk fun n => max n 1 := by
  rintro (f | _) σ h <;> try cases h
  cases f with
  | g w y =>
    refine ⟨boxed tail σ.1.1 (.g w y), ?_, fun n => ?_⟩
    · show (fun r => (r.1, r.2, σ.2)) <$> (·, σ.1) <$> (call (Svc.g w y)).via (boxed tail σ.1.1) = _
      rw [via_call, Functor.map_map]; rfl
    · rw [boxed]; cases srcAt σ.1.1 w y with
      | some x => exact (weigh_own σ.1.1 [] _ n).2
      | none =>
        rw [Option.elim_none, boxG]; split
        exacts [⟨rfl, le_max_left .., fun _ => trivial⟩, ⟨le_max_right .., fun _ => trivial⟩]
  | hash y => exact ⟨side (pub (.hash y)), rfl, fun n => ⟨le_max_right .., fun _ => trivial⟩⟩
  | prf a b c =>
    refine ⟨side ((cells (σ.1.1.ask (.prf a b c))).via (lift σ.2)), ?_, fun n => ?_⟩
    · obtain ⟨⟨s, g⟩, hs⟩ := σ
      refine (host_rest (M := M) tail k (x := .ask (.prf a b c)) id ((s, g), hs)).trans ?_
      simp only [rest]
      simp only [op, Option.elim_none, noted, level, askAt_prf (show 4 ≤ 5 by decide), side, Hop.via_map, Functor.map_map]; rfl
    · simp only [HiddenStore.ask]; split
      exacts [(weigh_own σ.1.1 σ.2 _ n).1, ⟨le_max_right .., fun _ => trivial⟩]
omit [NeZero M] in
theorem calls_side (p : Lv β) (n : ℕ) : Law.Calls (onBelow KemSeed.isAsk) (side (M := M) p) n := by
  induction p with
  | ret a => trivial
  | draw q f ih => exact fun b _ => ih b
  | ask z f ih => exact ⟨Nat.zero_le _, ih⟩
def Svc.isG : Svc → Bool | .g .. => true | _ => false
theorem calls_op {s : HiddenStore G} {x : SecretCall G} {p} (h : op s x = some p) : Law.Calls Svc.isG p 8 := by
  have g (e w ok y) : Law.Calls Svc.isG (gS e w ok y) 1 := by cases e <;> exact calls_one _
  have m {γ δ : Type} (f : γ → δ) {q : Sv γ} {n} (u : Law.Calls Svc.isG q n) (l : n ≤ 8) : Law.Calls Svc.isG (f <$> q) 8 :=
    calls_le (m := 0) u (fun _ => trivial) l
  cases x with
  | ask f => cases f <;> cases h; exact Law.calls_mono (calls_one _) (by decide)
  | commitHash n key y => cases h; exact m _ (g ..) (by decide)
  | draws n x => cases h; split; exacts [trivial, m _ (g ..) (by decide)]
  | refused n x =>
    rcases x with x | _ <;> cases h
    split; exacts [trivial, m _ (g ..) (by decide)]
  | dither n y r => cases h; exact m _ (calls_each fun _ => g ..) le_rfl
  | wide n => cases h; exact m _ (calls_each fun _ => g ..) (by decide)
  | disclose n l => cases h; cases s.names.getD n (.inr []); exacts [Law.calls_mono (calls_one _) (by decide), trivial]
  | _ => cases h
theorem calls_foldlM {Q σ α : Type} {R : Q → Type} {c : Q → Bool} {f : σ → α → Prog Q R σ} (h : ∀ s a, Law.Calls c (f s a) 0) (l : List α) :
    ∀ s, Law.Calls c (l.foldlM f s) 0 := by
  induction l with
  | nil => exact fun _ => trivial
  | cons a l ih => exact fun s => by rw [List.foldlM_cons]; exact calls_le (h s a) ih le_rfl
theorem calls_fall (s : HiddenStore G) (h : Party G) : Law.Calls Svc.isG (fallS s h) 8 := by
  refine Law.calls_mono (n := 0) ?_ (by decide)
  refine calls_le (m := 0) (calls_foldlM (fun s e => ?_) _ _) (fun _ => calls_le (m := 0) (calls_foldlM (fun D c => ?_) _ _)
    (fun _ => calls_le (m := 0) (calls_foldlM (fun s x => ?_) _ _) (fun _ => trivial) le_rfl) le_rfl) le_rfl
  · unfold pairUp; split; exacts [trivial, fun _ _ => trivial]
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact fun _ _ => trivial
theorem calls_boxed (s : HiddenStore G) (y : Svc) : Law.Calls (onBelow KemSeed.isAsk) (boxed (M := M) tail s y) (1 * (Svc.isG y).toNat) := by
  have ex (c) : Law.Calls (onBelow KemSeed.isAsk) (extra (M := M) tail s c) 0 := by
    unfold extra; cases (s.made.find? (·.2 = c)).filter fun _ => tail; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  cases y with
  | g w y =>
    rw [boxed]; cases srcAt s w y with
    | some x => exact calls_side _ _
    | none => rw [Option.elim_none, boxG]; split; exacts [⟨le_rfl, fun _ => trivial⟩, calls_side _ _]
  | «at» => exact calls_le (m := 0) (ex _) (fun _ => ⟨le_rfl, fun _ => trivial⟩) le_rfl
  | «show» => exact calls_le (m := 0) (ex _) (fun _ => ⟨le_rfl, fun _ => trivial⟩) le_rfl
theorem calls_host (x : SecretCall G) (σ) : Law.Calls (onBelow KemSeed.isAsk) (host (M := M) tail k x σ) 8 := by
  have m {γ δ : Type} (f : γ → δ) {q : Kp M γ} (u : Law.Calls (onBelow KemSeed.isAsk) q 8) :
      Law.Calls (onBelow KemSeed.isAsk) (f <$> q) 8 := calls_le (m := 0) u (fun _ => trivial) le_rfl
  by_cases h : IsFall x
  · cases x <;> try exact h.elim
    exact m _ (Law.calls_mono (calls_via (k := 1) (calls_fall ..) (calls_boxed tail _)) le_rfl)
  · rw [host_rest tail k h, rest]
    refine m _ ?_
    cases e : op σ.1.1 x with
    | none => exact calls_side _ _
    | some p => exact m _ (Law.calls_mono (calls_via (k := 1) (calls_op e) (calls_boxed tail _)) le_rfl)
theorem steps : (layer M tail k).Steps Sec.isOra (onBelow KemSeed.isAsk) (fun _ => True) 8 :=
  ⟨fun _ => spends_of (P := fun _ => True) (fun _ _ => trivial) (leaves_true _),
    fun x σ _ _ => spends_of (P := fun _ => True) (calls_host tail k x σ) (leaves_true _), fun _ _ _ => trivial⟩
theorem note_op {s : HiddenStore G} {x : SecretCall G} {p} (h : op s x = some p) (g : Log) (r) : g.note k s x r = g := by
  cases x <;> first | rfl | cases h
theorem note_shown (s : HiddenStore G) (l f) (x : SecretCall G) (g : Log) (r) : g.note k { s with disclosed := l, fixed := f } x r = g.note k s x r := by
  cases x <;> rfl
theorem led_length (n : Common.Dig) : (encode [List.ofFn n]).length = 67 := by
  simp only [encode_form, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons, List.length_append, List.length_reverse,
    le, List.length_map, List.length_range, List.length_ofFn]
  decide
theorem led_inj {n n' : Common.Dig} {y y' : Bytes} (h : encode [List.ofFn n] ++ y = encode [List.ofFn n'] ++ y') : n = n' ∧ y = y' := by
  obtain ⟨a, b⟩ := List.append_inj h (by rw [led_length, led_length])
  simp only [encode_form, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_ofFn, List.cons.injEq, true_and,
    List.append_cancel_left_eq, List.cons_append] at a
  exact ⟨List.ofFn_injective a, b⟩
theorem led_eq {y : Bytes} (h : Led y) : y = encode [List.ofFn h.choose] ++ y.drop 67 := by
  have := List.prefix_iff_eq_append.1 h.choose_spec
  rw [led_length] at this; exact this.symm
omit [NeZero M] in
theorem boxed_led (w : Bytes) (n : Common.Dig) (y : Bytes) :
    boxG (M := M) w (encode [List.ofFn n] ++ y) = .ask (.inl (.ask n (w, y))) .ret := by
  have h : Led (encode [List.ofFn n] ++ y) := ⟨n, List.prefix_append ..⟩
  obtain ⟨a, b⟩ := led_inj (led_eq h)
  rw [boxG, dif_pos h, ← a, ← b]
end MoulinHelped.Adaptive.OnBytes.Linking.Hide
