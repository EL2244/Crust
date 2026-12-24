import MoulinMajority.Proof.KemSeedTool
import MoulinMajority.Proof.LinkHideDefs
open Common Common.Hop
noncomputable section
namespace MoulinMajority.Linking.Hide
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
variable [NeZero M]
def boxed : (x : Svc) → Kp M x.Reply
  | .g w y => if h : Led y then .ask (.inl (.ask h.choose (w, y.drop 67))) .ret else side (pub (.g w y))
  | .at c w y ok => .ask (.inl (.eval (.ofNat M c, false) (w, y) ok)) .ret
  | .show c => .ask (.inl (.show (.ofNat M c, false))) fun n => .ret (List.ofFn n)
def wideAt (j : Fin 4) : Rest := (label "draw", encode [text "wide", le 2 j])
def wides (h : Hd M) : Kp M (Fin 4 → Stream) := each 4 fun j => .ask (.inl (.eval h (wideAt j) draw_ok)) .ret
variable (k : Kit G)
def rest (x : SecretCall G) (σ : HiddenStore G × Log) : Kp M (x.Reply × HiddenStore G × Log) :=
  (op σ.1 x).elim (side (noted k (level k 5) x σ)) fun p => (·, σ) <$> p.via boxed
def host : (x : SecretCall G) → (HiddenStore G × Log) × ℕ → Kp M (x.Reply × (HiddenStore G × Log) × ℕ)
  | .wideMask, σ => (fun v => (wideOf v, σ.1, σ.2 + 1)) <$> wides (.ofNat M σ.2, true)
  | x, σ => (fun r => (r.1, r.2, σ.2)) <$> rest k x σ.1
theorem host_rest {x : SecretCall G} (h : x ≠ .wideMask) (σ) : host (M := M) k x σ = (fun r => (r.1, r.2, σ.2)) <$> rest k x σ.1 := by
  cases x <;> first | rfl | exact (h rfl).elim
variable (M) in
def layer : Layer (Party G → Bytes) (SecretCall.Reply (G := G)) Bool Unit (KReply M) Bool where
  σ := (HiddenStore G × Log) × ℕ
  Z := Cell ⊕ Names
  V := Two Cell.Ans Names.Ans
  ν := laws Cell.law Names.law
  first _ := (fun r => (r.1, r.2, 0)) <$> begin k
  host := host k
  last b σ := pure (Log.verdict b σ.1)
theorem profile : (layer M k).Profile Sec.isOra KemSeed.isAsk fun n => max n 1 := by
  rintro (f | _) σ h <;> try cases h
  cases f with
  | g w y =>
    refine ⟨boxed (.g w y), ?_, fun n => ?_⟩
    · show (fun r => (r.1, r.2, σ.2)) <$> (·, σ.1) <$> (call (Svc.g w y)).via boxed = _
      rw [via_call, Functor.map_map]; rfl
    · rw [boxed]; split
      exacts [⟨rfl, le_max_left .., fun _ => trivial⟩, ⟨le_max_right .., fun _ => trivial⟩]
  | hash y => exact ⟨side (pub (.hash y)), rfl, fun n => ⟨le_max_right .., fun _ => trivial⟩⟩
  | prf a b c => exact ⟨side (pub (.prf a b c)), rfl, fun n => ⟨le_max_right .., fun _ => trivial⟩⟩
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
  | disclose n l => cases h; cases s.names.getD n (.inr []); exacts [Law.calls_mono (calls_one _) (by decide), trivial]
  | _ => cases h
theorem calls_host (x : SecretCall G) (σ) : Law.Calls (onBelow KemSeed.isAsk) (host (M := M) k x σ) 8 := by
  have m {γ δ : Type} (f : γ → δ) {q : Kp M γ} (u : Law.Calls (onBelow KemSeed.isAsk) q 8) :
      Law.Calls (onBelow KemSeed.isAsk) (f <$> q) 8 := calls_le (m := 0) u (fun _ => trivial) le_rfl
  by_cases h : x = .wideMask
  · subst h; exact m _ (Law.calls_mono (calls_each (n := 0) fun _ => calls_call _ le_rfl) (by decide))
  · rw [host_rest k h, rest]
    refine m _ ?_
    cases e : op σ.1.1 x with
    | none => exact calls_side _ _
    | some p =>
      refine m _ (Law.calls_mono (calls_via (k := 1) (calls_op e) fun y => ?_) le_rfl)
      cases y with
      | g w y => rw [boxed]; split; exacts [⟨le_rfl, fun _ => trivial⟩, calls_side _ _]
      | «at» => exact ⟨le_rfl, fun _ => trivial⟩
      | «show» => exact ⟨le_rfl, fun _ => trivial⟩
theorem steps : (layer M k).Steps Sec.isOra (onBelow KemSeed.isAsk) (fun _ => True) 8 :=
  ⟨fun _ => spends_of (P := fun _ => True) (fun _ _ => trivial) (leaves_true _),
    fun x σ _ _ => spends_of (P := fun _ => True) (calls_host k x σ) (leaves_true _), fun _ _ _ => trivial⟩
theorem note_op {s : HiddenStore G} {x : SecretCall G} {p} (h : op s x = some p) (g : Log) (r) : g.note k s x r = g := by
  cases x <;> first | rfl | cases h
theorem note_shown (s : HiddenStore G) (l) (x : SecretCall G) (g : Log) (r) : g.note k { s with disclosed := l } x r = g.note k s x r := by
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
theorem boxed_led (w : Bytes) (n : Common.Dig) (y : Bytes) :
    boxed (M := M) (.g w (encode [List.ofFn n] ++ y)) = .ask (.inl (.ask n (w, y))) .ret := by
  have h : Led (encode [List.ofFn n] ++ y) := ⟨n, List.prefix_append ..⟩
  obtain ⟨a, b⟩ := led_inj (led_eq h)
  rw [boxed, dif_pos h, ← a, ← b]
end MoulinMajority.Linking.Hide
