import Cost.Proof.StepCase
import Rime.Counted.Proof.Outer.MarkHash
open Cost Rime.Counted.Witness
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
namespace Rime.Counted.Outer
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans)
open Cost.Data (code)
open Rime.Counted.Library.Programs (atop port tuple)
open scoped ENNReal
open Rime.Shake (Under Mid Mark Stage value hashed toMark markReply markRec bad)
variable {x : Caps} {E : Library} {δ : ℝ≥0∞} {φ : Fees} {κ : Dues} {v w : Val} {c c' : Code} {n n' a b k : ℕ} {α β : Type}

section
variable {Q : Type} {R : Q → Type} {J : Port Q R}
theorem sim_leaves {γ : Type} {P : α → γ → ℕ → Prop} {p : Prog Q R α} {m : Cost.Run γ} (h : Sim δ J P p m) {L : α → Prop} :
    Leaves L p → Sim δ J (fun a y g => P a y g ∧ L a) p m := by
  induction h with
  | ret h => exact fun l => .ret ⟨h, l⟩
  | ask hc _ ih => exact fun l => .ask hc fun r w hr => ih r w hr (l r)
  | draw C b hC _ ih => exact fun l => .draw C b hC fun z hz => ih z hz (l z.1)
  | alike h h' _ ih => exact fun l => .alike h h' (ih (h.2.leaves l))
theorem ex_leaves {p : Prog Q R α} {r : Cost.Rep α} (h : Cost.Ex E δ J v p r c n) {L : α → Prop} (l : Leaves L p) :
    Cost.Ex E δ J v p (fun a w => r a w ∧ L a) c n := ⟨(sim_leaves h.out l).mono fun _ _ _ ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩⟩
theorem leaves_seq {P : α → Prop} {P' : β → Prop} : ∀ {p : Prog Q R α} {f : α → Prog Q R β}, Leaves P p → (∀ a, P a → Leaves P' (f a)) →
    Leaves P' (p >>= f)
  | .ret a, _, h, H => H a h
  | .draw _ _, _, h, H => fun b => leaves_seq (h b) H
  | .ask _ _, _, h, H => fun b => leaves_seq (h b) H
theorem leaves_after {P' : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P' (f a)) : Leaves P' (p >>= f) :=
  leaves_seq (leaves_all (P := fun _ => True) (fun _ => trivial) p) fun a _ => h a
theorem leaves_every : ∀ {n : ℕ} {P : Fin n → α → Prop} {f : Fin n → Prog Q R α}, (∀ i, Leaves (P i) (f i)) →
    Leaves (fun g => ∀ i, P i (g i)) (each n f)
  | 0, _, _, _ => fun i => i.elim0
  | _ + 1, _, _, h => leaves_seq (h 0) fun _ ha => leaves_seq (leaves_every fun i => h i.succ) fun _ hv i => Fin.cases ha hv i
end
theorem fun_le [Cost.Data α] [Cost.Data β] : ∀ {n : ℕ} {f : Fin n → α} {g : Fin n → β}, (∀ j, (code (f j)).size ≤ (code (g j)).size + k) →
    (code f).size ≤ (code g).size + n * k
  | 0, _, _, _ => Nat.le_add_right 1 _
  | n + 1, f, g, h => by
    have := fun_le (f := fun j => f j.succ) (g := fun j : Fin n => g j.succ) fun j => h j.succ
    have := h 0
    change (code (List.ofFn f)).size ≤ (code (List.ofFn g)).size + _
    rw [List.ofFn_succ, List.ofFn_succ, Nat.succ_mul]
    change _ + (code fun j : Fin n => f j.succ).size + 1 ≤ _ + (code fun j : Fin n => g j.succ).size + 1 + _
    omega

theorem size_none [Cost.Data α] : (code (none : Option α)).size = 1 := rfl
theorem size_some [Cost.Data α] (a : α) : (code (some a)).size = (code a).size + 3 := by
  change (num 1).size + _ + 1 = _; simp only [Val.size, size_small]; omega
theorem bad_size : (code (bad : Mark Bytes)).size = 266 := by
  simp only [bad, size_pair, Cost.Met.bytes_size, b_size, List.length_nil, size_none]
@[irreducible] def badCode : Code := quote (code (bad : Mark Bytes))
instance : Sized badCode 266 := ⟨by unfold badCode; rw [size_quote, bad_size]⟩
instance : Ev E v (bad : Mark Bytes) (sized 266) badCode 266 := by
  unfold badCode; exact ⟨_, _, run_quote E v _, ⟨rfl, bad_size.le⟩, bad_size.le⟩
@[irreducible] def ctxCode (s : String) : Code := word (context s)
instance : Fact ((context "round").length ≤ 19) := ⟨by decide +kernel⟩
instance : Fact ((context "certify").length ≤ 19) := ⟨by decide +kernel⟩
instance {s : String} [h : Fact ((context s).length ≤ 19)] : Sized (ctxCode s) 154 :=
  ⟨by unfold ctxCode; have := h.out; exact Sized.out.trans (by omega)⟩
instance {s : String} [h : Fact ((context s).length ≤ 19)] : Ev E v (context s) (sized 154) (ctxCode s) 154 := by
  unfold ctxCode; exact ev_word _ h.out
instance {y : Bytes} {d : Dig} [h : Fact (y.length ≤ 19)] : Fact (y.length + d.bytes.length ≤ 128) :=
  ⟨by have := h.out; have : d.bytes.length = 64 := List.length_ofFn; omega⟩
instance {d : Dig} [h : Ev E v d (sized b) c n] : Ev E v d.bytes (sized b) c n := h.as fun _ => id
def marking (x : Caps) (z : B 2592 × Bytes × Dig × Bytes) : Marking x (Mark Bytes) :=
  (fun b : Bool => if b then whole (((z.2.1, z.2.2.1.bytes), 0), some z.2.2.2) else bad) <$> (x.S.verify z.1 z.2.1 z.2.2.1.bytes z.2.2.2).via (onMid x)
def verifying (x : Caps) (κ : Dues) (φ : Fees) : ℕ := κ.verify + x.b * (x.lam + 83) + x.b * hashFee φ x.lam
theorem marking_made (x : Caps) : Made 700 fun c => ∀ E δ φ κ [Scheme E x κ] a b z w [Fact (z.2.1.length ≤ 19)],
    both (sized b) (both (sized 154) (both (sized 514) (sized a))) z w →
    Cost.Ex E δ (atop E (midPort x φ)) w (marking x z) (sized (a + 936)) c (a + verifying x κ φ + 22300) := by
  apply Exists.intro; refine ⟨fun E δ φ κ _ a b z w _ e => ?_, ?_⟩
  · have : Has _ z w := ⟨e⟩
    unfold marking
    refine Ex.mono inferInstance (fun _ _ => sized_le (by omega)) ?_
    simp only [verifying, Nat.mul_add]; omega
  · exact Sized.out.trans (by decide +kernel)
instance {z} [Scheme E x κ] [h : Ev E v z (both (sized b) (both (sized 154) (both (sized 514) (sized a)))) c n] [Fact (z.2.1.length ≤ 19)] :
    Cost.Ex E δ (atop E (midPort x φ)) v (marking x z) (sized (a + 936)) (.comp (marking_made x).code c) (n + (a + verifying x κ φ + 22300) + 1) :=
  Ex.from h fun w e => (marking_made x).spec E δ φ κ a b z w e
theorem marking_size {vk y d s} (h : y.length ≤ 19) : Leaves (fun m => (code m).size ≤ (code s).size + 936) (marking x (vk, y, d, s)) := by
  refine leaves_after _ fun b => ?_
  cases b
  · exact bad_size.le.trans (by omega)
  · change (code (((y, d.bytes), (0 : Key)), some s)).size ≤ _
    have : d.bytes.length = 64 := List.length_ofFn
    simp only [size_pair, Cost.Met.bytes_size y, Cost.Met.bytes_size d.bytes, b_size, size_some]; omega
theorem mark_size {m : Mark Bytes} (h : MarkOk m) : (code m).size ≤ 1290 := by
  obtain ⟨⟨⟨y, z⟩, r⟩, _⟩ := m
  obtain ⟨h, rfl⟩ := h
  simp only [size_pair, Cost.Met.bytes_size, b_size, size_none] at *; omega

def keysOf (p : Description x.G) : Fin x.ρ.n → B 2592 := p.keys
instance {p : Description x.G} [h : Ev E v p (sized b) c n] : Ev E v (keysOf p) (sized b) (.comp .snd c) (n + 1 + 1) :=
  h.comp fun _ g => Ev.by rfl ⟨by rw [g.1]; rfl, by have := g.2; rw [g.1] at *; exact (le_pair this).2⟩ le_rfl
abbrev Seconds (x : Caps) (σ : Type) := Fin x.ρ.n → SecondEntry x.G × σ
def roundAt (vw : Dig) (p : Description x.G) (i : Fin x.ρ.n) (s : Bytes) (mr : Mark Bytes) (e : Seconds x Bytes) (j : Fin x.ρ.n) :
    Marking x (SecondEntry x.G × Mark Bytes) := digestAt (.entry (.two (e j).1)) >>= fun d₀ =>
  digestAt (.round vw 2 (number (G := x.G) j) d₀) >>= fun d => marking x (keysOf p j, context "round", d, (e j).2) >>= fun m =>
    pure (whole ((e j).1, if j = i then (if (e j).2 = s ∧ m.1.1 = mr.1.1 then mr else bad) else m))
def markTwo (p : Description x.G) (i : Fin x.ρ.n) (e₁ : Fin x.ρ.n → FirstEntry) (s : Bytes) (mr : Mark Bytes) (e : Seconds x Bytes) :
    Marking x (Seconds x (Mark Bytes)) :=
  digestAt (.description p) >>= fun pid => each x.ρ.n (fun j => digestAt (.entry (.one (e₁ j)))) >>= fun ds =>
    digestAt (.view pid 1 (List.ofFn ds) []) >>= fun vw => each x.ρ.n (roundAt vw p i s mr e)
theorem two_eq (p i e₁ s mr e) : hashed (markReply x.C x.S p i (.wait e₁ s mr) (.two e)) = (fun y => .two y) <$> markTwo p i e₁ s mr e := by
  refine (via_seq _ _ _).trans ((congrArg (· >>= _) (value_view p _)).trans ?_)
  refine (bind_bind _ _ _).trans (Eq.trans (congrArg _ (funext fun pid => ?_)) (bind_bind _ _ _).symm)
  refine (bind_bind _ _ _).trans (Eq.trans (congrArg _ (funext fun ds => ?_)) (bind_bind _ _ _).symm)
  refine Eq.trans (congrArg _ (funext fun vw => ?_)) (bind_bind _ _ _).symm
  refine (via_fmap _ _ _).trans (congrArg _ ((via_every _ _).trans (congrArg _ (funext fun j => ?_))))
  have mark (d) : (toMark x.C x.S (p.keys j) "round" d (e j).2).via (onMid x) = marking x (keysOf p j, context "round", d, (e j).2) :=
    via_fmap _ _ _
  refine (via_seq _ _ _).trans ((congrArg (· >>= _) (value_round vw j (e j).1)).trans ((bind_bind _ _ _).trans
    (congrArg _ (funext fun d₀ => ?_))))
  refine congrArg (digestAt _).bind (funext fun d => ?_)
  refine (via_seq _ _ _).trans (congrArg₂ Prog.bind (mark d) (funext fun m => congrArg Prog.ret (Prod.ext rfl ?_)))
  dsimp only [whole]; congr!
abbrev Certs (x : Caps) (σ : Type) := Fin x.ρ.n → Box × σ
def boxAt (gid : Dig) (p : Description x.G) (e : Certs x Bytes) (j : Fin x.ρ.n) : Marking x (Box × Mark Bytes) :=
  digestAt (.certify gid (number (G := x.G) j) (e j).1) >>= fun d => marking x (keysOf p j, context "certify", d, (e j).2) >>= fun m =>
    pure (whole ((e j).1, m))
def markCerts (p : Description x.G) (V : Dig) (P : Public x.G) (e : Certs x Bytes) : Marking x (Certs x (Mark Bytes)) :=
  digestAt (.description p) >>= fun pid => digestAt (.publicValues P) >>= fun d => digestAt (.group pid V d) >>= fun gid => each x.ρ.n (boxAt gid p e)
theorem rec_eq (p r) : hashed (markRec x.C x.S p r) = (⟨r.V, r.pub, ·⟩) <$> markCerts p r.V r.pub r.seals := by
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_)))
  refine (via_fmap _ _ _).trans (congrArg _ ((via_every _ _).trans (congrArg _ (funext fun j => ?_))))
  exact congrArg _ (funext fun _ => (via_fmap _ _ _).trans (congrArg _ (via_fmap _ _ _)))
theorem two_size [r : Fact (x.ρ ∈ Rime.rows)] {p : Description x.G} {i e₁ s mr e} (h : MarkOk mr) :
    Leaves (fun y => (code y).size ≤ (code e).size + 6450) (markTwo p i e₁ s mr e) := by
  have := mark_size h; have := bad_size; have := Nat.mul_le_mul_right 1290 (rows_n r.out)
  refine leaves_after _ fun _ => leaves_after _ fun _ => leaves_after _ fun _ => Leaves.mono (leaves_every
    (P := fun j y => (code y).size ≤ (code (e j)).size + 1290) fun j => leaves_after _ fun _ => leaves_after _ fun _ =>
      leaves_seq (marking_size Fact.out) fun m hm => ?_) fun y hy => (fun_le hy).trans (by omega)
  change (code (e j).1).size + (code (ite _ _ _ : Mark Bytes)).size + 1 ≤ (code (e j).1).size + (code (e j).2).size + 1 + _
  split_ifs <;> omega
theorem certs_size [r : Fact (x.ρ ∈ Rime.rows)] {p : Description x.G} {V P e} :
    Leaves (fun y => (code y).size ≤ (code e).size + 4700) (markCerts p V P e) := by
  have := Nat.mul_le_mul_right 936 (rows_n r.out)
  refine leaves_after _ fun _ => leaves_after _ fun _ => leaves_after _ fun _ => Leaves.mono (leaves_every
    (P := fun j y => (code y).size ≤ (code (e j)).size + 936) fun j => leaves_after _ fun _ =>
      leaves_seq (marking_size Fact.out) fun m hm => ?_) fun y hy => (fun_le hy).trans (by omega)
  change (code (e j).1).size + (code m).size + 1 ≤ (code (e j).1).size + (code (e j).2).size + 1 + _
  omega
theorem party_var [Fact (x.ρ ∈ Rime.rows)] [Cost.Data α] {e : Fin x.ρ.n → α} {j : Fin x.ρ.n} (h : Var v e (sized a) c n) :
    Var (pair v (code j)) (e j) (sized (code (e j)).size) (.comp .fst (.comp (.loop past) (.pair .snd (.comp c .fst)))) (n + 68) := ⟨fun E => by
  have : Has (sized 4) j (code j) := ⟨rfl, party_size j⟩
  have h' : Ev E (pair v (code j)) ((List.ofFn e).drop j.val) (many (sized a) 5) _ _ := inferInstance
  refine (h'.comp (c' := .fst) (m' := 1) fun u g => ?_).le (by omega)
  rw [List.drop_eq_getElem_cons (by simp), List.getElem_ofFn] at g
  obtain ⟨_, _, rfl, ⟨rfl, -⟩, -⟩ := g.split
  exact ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩⟩
theorem party_fact [Cost.Data α] [A : Fact (a + 2 ^ 14 ≤ φ.β)] {e : Fin x.ρ.n → α} (h : sized a e w) (j) :
    (code (e j)).size ≤ a ∧ Fact ((code (e j)).size + 2 ^ 14 ≤ φ.β) :=
  have := (entry_le e j).trans (h.1 ▸ h.2); ⟨this, ⟨by have := A.out; omega⟩⟩
theorem entry_made (x : Caps) : Made 1163 fun c => ∀ E δ φ [Lends E x φ] a [Fact (a + 2 ^ 14 ≤ φ.β)] (e : Fin x.ρ.n → FirstEntry) w, sized a e w → ∀ j,
    Cost.Ex E δ (atop E (midPort x φ)) (pair w (code j)) (digestAt (.entry (.one (e j)))) (sized 514) c
           (light φ 580 70 + (632 + φ.bit) * (code (e j)).size) := by
  apply Exists.intro; refine ⟨fun E δ φ _ a _ e w h j => ?_, ?_⟩
  · have := party_var (j := j) (Var.by (c := .id) (fun _ => rfl) h); have := (party_fact (φ := φ) h j).2
    exact Ex.mono inferInstance (fun _ _ => id) (by simp only [light, Nat.add_mul, Nat.mul_comm φ.bit]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem round_made (x : Caps) : Made 3620 fun c => ∀ E δ φ κ [Lends E x φ] [Scheme E x κ] a vw (p : Description x.G) (i : Fin x.ρ.n) s mr
    (e : Seconds x Bytes) w, both (sized 514) (both described (both (sized 4) (both (sized (2 ^ 23 + 3)) (both (sized 1290) (sized a)))))
      (vw, p, i, s, mr, e) w → ∀ j, Cost.Ex E δ (atop E (midPort x φ)) (pair w (code j)) (roundAt vw p i s mr e j) (sized (2 * a + 1300)) c
      (light φ 13378 170335 + light φ 1826 23828 + verifying x κ φ + 8414400 + 3 * (code (e j)).size) := by
  apply Exists.intro; refine ⟨fun E δ φ κ _ _ a vw p i s mr e w h j => ?_, ?_⟩
  · have := Var.by (a := vw) (c := .fst) (fun _ => rfl) h.1
    have := Var.by (a := p) (c := .comp .fst .snd) (fun _ => rfl) h.2.1
    have := Var.by (a := i) (c := .comp .fst (.comp .snd .snd)) (fun _ => rfl) h.2.2.1
    have := Var.by (a := s) (c := .comp .fst (.comp .snd (.comp .snd .snd))) (fun _ => rfl) h.2.2.2.1
    have := Var.by (a := mr) (c := .comp .fst (.comp .snd (.comp .snd (.comp .snd .snd)))) (fun _ => rfl) h.2.2.2.2.1
    have he : sized a e _ := h.2.2.2.2.2
    have := party_var (j := j) (Var.by (a := e) (c := .comp .snd (.comp .snd (.comp .snd (.comp .snd .snd)))) (fun _ => rfl) he)
    have := (entry_le e j).trans (he.1 ▸ he.2)
    have : Has (sized 4) j (code j) := ⟨rfl, party_size j⟩
    unfold roundAt
    exact Ex.mono inferInstance (fun _ _ => sized_le (by omega)) (by simp only [size_small]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem box_made (x : Caps) : Made 2240 fun c => ∀ E δ φ κ [Lends E x φ] [Scheme E x κ] a [Fact (a + 2 ^ 14 ≤ φ.β)] V (p : Description x.G)
    (e : Certs x Bytes) w, both (sized 514) (both described (sized a)) (V, p, e) w → ∀ j,
      Cost.Ex E δ (atop E (midPort x φ)) (pair w (code j)) (boxAt V p e j) (sized (2 * a + 937)) c
      (light φ 1230 12924 + verifying x κ φ + 23100 + (19 + φ.bit) * (code (e j)).size) := by
  apply Exists.intro; refine ⟨fun E δ φ κ _ _ a _ V p e w h j => ?_, ?_⟩
  · have := Var.by (a := V) (c := .fst) (fun _ => rfl) h.1
    have := Var.by (a := p) (c := .comp .fst .snd) (fun _ => rfl) h.2.1
    have he : sized a e _ := h.2.2
    have := party_var (j := j) (Var.by (a := e) (c := .comp .snd .snd) (fun _ => rfl) he)
    obtain ⟨_, _⟩ := party_fact (φ := φ) he j
    have : Has (sized 4) j (code j) := ⟨rfl, party_size j⟩
    unfold boxAt
    exact Ex.mono inferInstance (fun _ _ => sized_le (by omega))
      (by simp only [light, Nat.add_mul, Nat.mul_comm φ.bit, size_small]; omega)
  · exact Sized.out.trans (by decide +kernel)
def twoWork (x : Caps) (κ : Dues) (φ : Fees) (a : ℕ) : ℕ := light φ 106378 5823645 + 5 * light φ 580 70 + light φ 3858 107770 +
  5 * (light φ 13378 170335 + light φ 1826 23828 + verifying x κ φ) + (635 + φ.bit) * a + 42073000
theorem two_made (x : Caps) : Made 7800 fun c => ∀ E δ φ κ [Lends E x φ] [Scheme E x κ] a [Fact (a + 2 ^ 14 ≤ φ.β)]
    (p : Description x.G) i e₁ s mr e w, both described (both (sized 4) (both (sized a) (both (sized (2 ^ 23 + 3)) (both (sized 1290) (sized a)))))
      (p, i, e₁, s, mr, e) w → Cost.Ex E δ (atop E (midPort x φ)) w (markTwo p i e₁ s mr e) (table (sized (2 * a + 1300))) c (twoWork x κ φ a) := by
  apply Exists.intro; refine ⟨fun E δ φ κ _ _ a _ p i e₁ s mr e w h => ?_, ?_⟩
  · have := Var.by (a := p) (c := .fst) (fun _ => rfl) h.1
    have h₁ : sized a e₁ _ := h.2.2.1; have h₂ : sized a e _ := h.2.2.2.2.2
    have A (u) := (ex_parties e₁ _ (h₁.1 ▸ h₁.2) ((entry_made x).spec E δ φ a e₁ _ h₁)).after (v := pair w u)
      (c' := .comp (.comp .fst (.comp .snd .snd)) .fst) rfl
    have B (y : Cost.Held (sized 514 : Cost.Rep Dig)) (z : Cost.Held (table (sized 514) : Cost.Rep (Fin x.ρ.n → Dig))) := (inferInstance :
      Cost.Ex E δ (atop E (midPort x φ)) (pair (pair w y.w) z.w) (digestAt (.view y.a 1 (List.ofFn z.a) [])) _ _ _)
    have C (vw u u' u'') (g : sized 514 vw u'') := (ex_parties e _ (h₂.1 ▸ h₂.2) ((round_made x).spec E δ φ κ a vw p i s mr e
      (pair u'' (pair w.fst (pair w.snd.fst w.snd.snd.snd))) ⟨g, h.1, h.2.1, h.2.2.2⟩)).after (v := pair (pair (pair w u) u') u'')
      (c' := .pair .snd (.comp (.pair .fst (.pair (.comp .fst .snd) (.comp .snd (.comp .snd .snd)))) (.comp .fst (.comp .fst .fst)))) rfl
    exact Ex.mono (ex_bind inferInstance fun pid u g => ex_bind (A u) fun ds u' g' => ex_bind (B ⟨pid, u, g⟩ ⟨ds, u', g'⟩) fun vw u'' g'' => C vw u u' u'' g'')
      (fun _ _ => id) (by simp only [twoWork, Nat.add_mul]; omega)
  · exact Sized.out.trans (by decide +kernel)
def certsWork (x : Caps) (κ : Dues) (φ : Fees) (a b : ℕ) : ℕ := light φ 106378 5823645 + light φ 323200 18500000 + light φ 2242 27960 +
  5 * (light φ 1230 12924 + verifying x κ φ) + (650 + φ.bit) * a + (19 + φ.bit) * b + 115800
theorem certs_made (x : Caps) : Made 9060 fun c => ∀ E δ φ κ [Lends E x φ] [Scheme E x κ] a b [Fact (a + 2 ^ 14 ≤ φ.β)] [Fact (b + 2 ^ 14 ≤ φ.β)]
    (p : Description x.G) V P e w, both described (both (sized 514) (both (sized a) (sized b))) (p, V, P, e) w →
      Cost.Ex E δ (atop E (midPort x φ)) w (markCerts p V P e) (table (sized (2 * b + 937))) c (certsWork x κ φ a b) := by
  apply Exists.intro; refine ⟨fun E δ φ κ _ _ a b _ _ p V P e w h => ?_, ?_⟩
  · have := Var.by (a := p) (c := .fst) (fun _ => rfl) h.1
    have := Var.by (a := V) (c := .comp .fst .snd) (fun _ => rfl) h.2.1
    have := Var.by (a := P) (c := .comp .fst (.comp .snd .snd)) (fun _ => rfl) h.2.2.1
    have h₂ : sized b e _ := h.2.2.2
    have B (y z : Cost.Held (sized 514 : Cost.Rep Dig)) := (inferInstance :
      Cost.Ex E δ (atop E (midPort x φ)) (pair (pair w y.w) z.w) (digestAt (.group y.a V z.a)) _ _ _)
    have C (gid u u' u'') (g : sized 514 gid u'') := (ex_parties e _ (h₂.1 ▸ h₂.2) ((box_made x).spec E δ φ κ b gid p e
      (pair u'' (pair w.fst w.snd.snd.snd)) ⟨g, h.1, h₂⟩)).after (v := pair (pair (pair w u) u') u'')
      (c' := .pair .snd (.comp (.pair .fst (.comp .snd (.comp .snd .snd))) (.comp .fst (.comp .fst .fst)))) rfl
    exact Ex.mono (ex_bind inferInstance fun pid u g => ex_bind inferInstance fun d u' g' => ex_bind (B ⟨pid, u, g⟩ ⟨d, u', g'⟩) fun gid u'' g'' =>
      C gid u u' u'' g'') (fun _ _ => id) (by simp only [certsWork, light, Nat.add_mul, Nat.mul_comm φ.bit]; omega)
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Outer
