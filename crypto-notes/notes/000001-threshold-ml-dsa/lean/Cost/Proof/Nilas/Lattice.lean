import Cost.Proof.Nilas.Plain
import Cost.Proof.Short.Top
/-! # The lattice solvers: the host of the guessed run over the programs of one signer -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Nilas
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)
open Circuit Shape
open Common.Ladder (Written)
open Short (Mem memory hostBy hostCode Few Coded Computes perMove closing)
variable {P : Params} {L g U u n : ℕ} {α' β γ : Type}

/-- Programs on H alone, among further oracles. -/
def alone (g : ℕ) : (x : (prices g).Q) → Prog Bytes (fun _ => Out) ((prices g).R x) | .inl y => call y | .inr e => e.elim
abbrev among (P : Params) (L g : ℕ) (p : Prog (prices g).Q (prices g).R β) : Prog _ (Private L P.b) β := (p.via (alone g)).via (left _)
theorem sim_among {T : β → γ → ℕ → Prop} {p : Prog (prices g).Q (prices g).R β} {m : Cost.Run γ} (h : Sim 0 (prices g).port T p m) :
    Sim 0 (wire (Private L P.b) g) T (among P L g p) m := by
  induction h with
  | ret h => exact .ret h
  | @ask T x u k k' hc _ ih =>
    rcases x with y | e
    exacts [Sim.ask (J := wire (Private L P.b) g) (x := .inl y) hc fun r w hr => (fee_wire (R' := Private L P.b) (.inl y)).symm ▸ ih r w hr.1, e.elim]
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike ⟨alike_via (alike_via h.1 _) _, (h.2.via _).via _⟩ h' ih
theorem ex_among {v p} {r : Rep β} {c n} (e : Ex (prices g).library 0 (prices g).port v p r c n) : Ex lib 0 (wire (Private L P.b) g) v (among P L g p) r c n :=
  ⟨sim_among ((ex_lib _).1 e).out⟩
theorem alone_hash (p : Prog Bytes (fun _ => Out) β) : (p.via (prices g).hash).via (alone g) = p :=
  (Common.via_via ..).trans (Common.via_self p)
theorem apart_pos {v w : Val} (h : v ≠ w) : 1 ≤ apart v w := by cases w <;> simp only [apart, if_neg h] <;> omega
theorem apart_via : ∀ c a b : Val, apart a c ≤ apart a b + 2 * apart b c ∧ apart (num 0) c ≤ apart (num 0) b + apart b c
  | .num n, a, b => by
    have one (a : Val) : apart a (num n) ≤ apart a b + apart b (num n) := by
      by_cases e : b = num n
      · rw [e]; omega
      · have := apart_pos e; have : apart a (num n) ≤ 1 := by simp only [apart]; split_ifs <;> omega
        omega
    have := one a; exact ⟨by omega, one _⟩
  | .pair x y, a, b => by
    by_cases e : b = pair x y
    · rw [e]; omega
    have h₁ := apart_via x a.fst b.fst; have h₂ := apart_via y a.snd b.snd; have := apart_parts a b
    have z : apart (num 0) b.fst + apart (num 0) b.snd ≤ apart (num 0) b := by
      cases b
      · simp [Val.fst, Val.snd, apart_self]
      · exact (Nat.le_succ _).trans_eq (if_neg nofun).symm
    have e₁ : apart (num 0) (pair x y) = apart (num 0) x + apart (num 0) y + 1 := if_neg nofun
    have e₂ : apart b (pair x y) = apart b.fst x + apart b.snd y + 1 := if_neg e
    have e₃ : apart a (pair x y) ≤ apart a.fst x + apart a.snd y + 1 := by rw [apart]; split_ifs <;> omega
    omega
theorem table_after {T : Val} {u : Shape} {s s' s'' : Val} {m m' : ℕ} (h : (Shape.table T u).Writes keyBits s s' m) (h' : (Shape.table T u).Writes keyBits s' s'' m') :
    (Shape.table T u).Writes keyBits s s'' (m + 2 * m') ∧ (s = num 0 → (Shape.table T u).Writes keyBits s s'' (m + m')) := by
  obtain ⟨K, a, b⟩ := h; obtain ⟨K', a', b'⟩ := h'
  have e (k) (hk : k ∉ K ∪ K') (e : k.size ≤ keyBits) := (a k (fun x => hk (mem_union_left _ x)) e).trans (a' k (fun x => hk (mem_union_right _ x)) e)
  have := apart_via s'' s s'
  have := Finset.sum_union_inter (s₁ := K) (s₂ := K') (f := fun k : Val => 2 * k.size + u.whole)
  exact ⟨⟨K ∪ K', e, by omega⟩, fun z => ⟨K ∪ K', e, by subst z; omega⟩⟩
theorem writes_mono : ∀ {φ : Shape} {s s' : Val} {m m' : ℕ}, φ.Writes keyBits s s' m → m ≤ m' → φ.Writes keyBits s s' m'
  | .node .., _, _, _, _, ⟨k, l, a, b⟩, e => ⟨k, by omega, a, writes_mono b (by omega)⟩
  | .table .., _, _, _, _, ⟨K, a, b⟩, e => ⟨K, a, b.trans e⟩
  | .known _, _, _, _, _, _, _ | .cell .., _, _, _, _, _, _ => trivial
theorem writes_after : ∀ {φ : Shape} {s s' : Val} {m m' : ℕ}, φ.Writes keyBits (num 0) s m → φ.Writes keyBits s s' m' → φ.Writes keyBits (num 0) s' (m + m')
  | .node .., _, _, _, _, ⟨k, l, a, b⟩, ⟨k', l', a', b'⟩ => ⟨k + k', by omega, writes_after a a', writes_mono (writes_after b b') (by omega)⟩
  | .table .., _, _, _, _, h, h' => (table_after h h').2 rfl
  | .known _, _, _, _, _, _, _ | .cell .., _, _, _, _, _, _ => trivial
section
variable {I Q α I' Q' : Type} {R : Q → Type} {R' : Q' → Type} [Data Q'] [∀ x, Data (R' x)] {E : Library} {ρ b : ℕ}
theorem ends_and {F : β → ℕ → Prop} {F' : β → Prop} : ∀ {m : Cost.Run β} {u u'}, Ends R' E ρ F m u → Ends R' E ρ (fun r _ => F' r) m u' → Ends R' E ρ (fun r k => F r k ∧ F' r) m u
  | .ret _, _, _, h, h' => ⟨h, h'⟩
  | .draw _ _, _, _, h, h' => fun b hb => ends_and (h b hb) (h' b hb)
  | .ask (.inl _) _, _, _, h, h' => ⟨h.1, fun x e r hr => ends_and (h.2 x e r hr) (h'.2 x e r hr)⟩
  | .ask (.inr _) _, _, _, h, h' => fun r hr => ends_and (h r hr) (h' r hr)
variable [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [Data α] [Data I'] [Data α'] {M : Reduction} {o : Q → Bool} {ok : Val → Prop} {φ : Shape}
  {f : Q → ℕ} {D : ℕ} (step : ∀ s, ok s → ∀ x, ¬ o x → Ends R' E ρ (fun r _ => φ.Writes keyBits s r.1.snd (f x)) (run E M.host (pair (code x) s)) 0)
include step
theorem own_room (a : Prog Q R α) : ∀ s n j J, M.Own α' R' E o ρ b ok a s n → φ.Writes keyBits (num 0) s j → Charged o f (fun _ => 0) a J → j + J ≤ D →
    M.Own α' R' E o ρ b (fun s => ok s ∧ φ.Writes keyBits (num 0) s D) a s n := by
  induction a with
  | ret a => exact fun s n j J h w _ e => ⟨⟨h.1, writes_mono w (by omega)⟩, h.2⟩
  | draw l k ih => exact fun s n j J h w c e => ⟨⟨h.1, writes_mono w (by omega)⟩, fun x hx => ih x s n j J (h.2 x hx) w (c x hx) e⟩
  | ask x k ih =>
    refine fun s n j J h w c e => ⟨⟨h.1, writes_mono w (by omega)⟩, ?_⟩
    have h2 := h.2
    change ite _ _ _ at h2 c ⊢
    split_ifs at h2 c ⊢ with hx
    exacts [fun r => ih r s n j J (h2 r) w (c r) e, Ends.mono (fun r m u => ⟨u.1.1, u.1.2.1, ih _ _ _ _ _ u.1.2.2 (writes_after w u.2) (c.2 _)
      (by have := c.1; omega)⟩) (ends_and h2 (step s h.1 x hx))]
theorem costs_room {A : I → Prog Q R α} {ι T j J : ℕ} (h : M.Costs I' α' R' E o ρ b A ι T ok) (hA : ∀ i, Charged o f (fun _ => 0) (A i) J) (e : j + J ≤ D)
    (first : ∀ i : I', Ends R' E ρ (fun r _ => φ.Writes keyBits (num 0) r.1.snd j) (run E M.first (code i)) 0) :
    M.Costs I' α' R' E o ρ b A ι T fun s => ok s ∧ φ.Writes keyBits (num 0) s D := fun i hi =>
  Ends.mono (fun r m u => ⟨u.1.1, u.1.2.1, own_room step _ _ _ _ _ u.1.2.2 u.2 (hA _) e⟩) (ends_and (h i hi) (first i))
omit step in
theorem costs_imp {A : I → Prog Q R α} {ι T : ℕ} {ok' : Val → Prop} (e : ∀ s, ok s → ok' s) (h : M.Costs I' α' R' E o ρ b A ι T ok) : M.Costs I' α' R' E o ρ b A ι T ok' := by
  have own (a : Prog Q R α) : ∀ s n, M.Own α' R' E o ρ b ok a s n → M.Own α' R' E o ρ b ok' a s n := by
    induction a with
    | ret a => exact fun s n h => ⟨e _ h.1, h.2⟩
    | draw l k ih => exact fun s n h => ⟨e _ h.1, fun x hx => ih x s n (h.2 x hx)⟩
    | ask x k ih =>
      refine fun s n h => ⟨e _ h.1, ?_⟩
      have h2 := h.2
      change ite _ _ _ at h2 ⊢
      split_ifs at h2 ⊢
      exacts [fun r => ih r s n (h2 r), Ends.mono (fun r m u => ⟨u.1, u.2.1, ih _ _ _ u.2.2⟩) h2]
  exact fun i hi => Ends.mono (fun r m u => ⟨u.1, u.2.1, own _ _ _ u.2.2⟩) (h i hi)
end

variable [Ok P]
instance : Few (signer P).cap := ⟨Ok.cap⟩
instance : Coded (signer P) where
  shown := inferInstanceAs (Data (Pad P.b))
  offset := inferInstanceAs (Data (Mat × Pad P.b))
  shown_standard := .vector _ (.zmod _ (by positivity))
  offset_standard := .prod (.vector 6 (.vector 5 (.vector 256 (.zmod q (by decide))))) (.vector _ (.zmod _ (by positivity)))
variable (P) in
def signerCode (sis : Bool) : Code := hostCode (signer P).cap (signer P).B Ok.B sis (Short.enc_made (Ok.b (P := P)).2).code (Short.point_made (Ok.b (P := P)).2 (Ok.R (P := P))).code
/-- On (the code of a call of the layer, the state of the one signer). -/
def lowCode (c : Code) : Code := .ite (.comp .fst .fst) (.pair (.comp .ask .fst) .snd)
  (.comp (.ite (.comp .fst .fst) c (.pair readCode .snd)) (.pair (.comp .snd .fst) .snd))
variable (P L g) in
abbrev under (sis : Bool) := beside (Priv.Ans (IK := (stock L).PK) (b := P.b)) fun x s => (hostBy (prices g) (signer P) sis x s).via (alone g)
/-- Each move of the one signer leaves a credit Γ, which counts its writes to the table. -/
theorem low_hosts (sis : Bool) (Γ : ℕ) (t₀ : Val) : Hosts lib 0 (lowPort P.b L (above g) (2 ^ 31 + toll g (2 ^ 15) + Γ)) (wire (Private L P.b) g)
    (fun k s t => memory s t ∧ ∃ j, k = j * Γ ∧ (Shape.table (num 0) slot).Writes keyBits t₀ t.fst (j * 60000))
    (under P L g sis) (lowCode (signerCode P sis)) where
  pass _ _ _ h := nomatch h
  call x v s t k e hs := by
    obtain rfl : v = code x := Sum.inl.inj e
    obtain ⟨hs, i, rfl, wr⟩ := hs
    have close {n d} (h : Ex lib 0 (wire (Private L P.b) g) (pair (code x) t) (under P L g sis x s) (fun y z => sized (2 ^ 17) y.1 z.fst ∧ memory y.2 z.snd ∧
          (Shape.table (num 0) slot).Writes keyBits t.fst z.snd.fst (d * 30000))
        (lowCode (signerCode P sis)) n) (e : n + 1 + d * Γ ≤ (lowPort P.b L (above g) (2 ^ 31 + toll g (2 ^ 15) + Γ)).fee x) :=
      h.out.mono fun y z j ⟨a, b⟩ => (⟨a.1, (i + d) * Γ, ⟨a.2.1, i + d, rfl, writes_mono (table_after wr a.2.2).1 (by omega)⟩, by rw [Nat.add_mul]; omega⟩ :
        (lowPort P.b L (above g) (2 ^ 31 + toll g (2 ^ 15) + Γ)).reply x y.1 z.1.fst ∧ ∃ k', (memory y.2 z.1.snd ∧ ∃ j, k' = j * Γ ∧
          (Shape.table (num 0) slot).Writes keyBits t₀ z.1.snd.fst (j * 60000)) ∧ z.2 + 1 + j + k' ≤ (lowPort P.b L (above g) (2 ^ 31 + toll g (2 ^ 15) + Γ)).fee x + i * Γ)
    have still (t : Val) (n) : (Shape.table (num 0) slot).Writes keyBits t t n := ⟨∅, fun _ _ _ => rfl, by simp [apart_self]⟩
    rcases x with x | z
    · by_cases hx : x.isHash
      · obtain y | _ | _ | _ := x <;> try cases hx
        obtain ⟨tbl, pw, dw, rfl, h1, h2⟩ := hs
        have a := ex_among (P := P) (L := L) (Short.hash_move (O := prices g) (S := signer P) (rest := pair pw dw) h1 y)
        have b : Ex lib 0 (wire (Private L P.b) g) _ ((·, s) <$> _) (fun y z => sized (2 ^ 17) y.1 z.fst ∧ memory y.2 z.snd ∧
            (Shape.table (num 0) slot).Writes keyBits tbl z.snd.fst (0 * 30000)) (.pair readCode .snd)
            (toll g (1 + (code y).size + 1) + 4 * (1 + (code y).size + 1) + 2 ^ 15 + 2) :=
          ⟨(a.out.maps (·, s) fun r => (pair r.1 (pair tbl (pair pw dw)), r.2 + 1 + 1)).mono (by
            rintro _ _ j ⟨o, z, ⟨p, p'⟩, rfl, rfl⟩; exact ⟨⟨sized_le (show 2 ^ 16 ≤ _ by decide) p, ⟨tbl, pw, dw, rfl, h1, h2⟩, still _ _⟩, (show z.2 + 1 + 1 + j = z.2 + j + 2 by omega).trans_le (Nat.add_le_add_right p' 2)⟩)⟩
        rw [← show under P L g sis (.inl (.hash y)) s = (·, s) <$> among P L g ((prices g).overlay s.2.1 y) from
          (congrArg (Prog.via _) (Common.via_map ..)).trans (Common.via_map ..)] at b
        refine close (ex_zero (k := 3) rfl ((ex_zero (k := 3) rfl b).after (k := 5) rfl)) ?_
        have key : ∀ a b c n : ℕ, 2 * b + 15 * n + 2 ^ 16 ≤ c → a ≤ b → 3 + (3 + (a + 4 * (1 + n + 1) + 2 ^ 15 + 2) + 1 + 5 + 1) + 1 + 1 + 0 * Γ ≤ c := by omega
        exact key _ _ _ _ (toll_over g (code y).size) (toll_up g (by omega))
      · have a := ex_among (P := P) (L := L) (Short.move_ex (O := prices g) (S := signer P) (t := 2 ^ 29) Ok.B sis
          (Short.computes_of ((Short.enc_made (Ok.b (P := P)).2).spec _) (by norm_num) (by norm_num))
          (Short.computes_of ((Short.point_made (Ok.b (P := P)).2 (Ok.R (P := P))).spec _) (by norm_num) (by norm_num)) hs x hx)
        have t₁ := toll_over g (code x).size; have t₂ := toll_ge (prices g) rfl (code x).size; have t₃ := toll_ge (prices g) rfl 16200
        have t₄ := toll_up g (show 16200 + 1088 ≤ 2 ^ 15 by omega); have t₅ : (prices g).fix ≤ toll g ((code x).size + 1088) := by
          rw [toll_is]; exact Nat.mul_le_mul_left g (show 2 ^ 16 / 1088 + 1 ≤ _ by omega)
        change _ ≤ toll g _ + _ at t₂ t₃
        have fee : (lowPort P.b L (above g) (2 ^ 31 + toll g (2 ^ 15) + Γ)).fee (.inl x) = 2 ^ 31 + toll g (2 ^ 15) + Γ + toll (above g) (code x).size := by
          cases x; exacts [absurd rfl hx, rfl, rfl, rfl]
        obtain ⟨j, e⟩ : ∃ j, (code x).fst = num (j + 1) := by cases x; exacts [absurd rfl hx, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩]
        exact close (d := 1) (ex_zero (k := 3) rfl ((ex_pos (w := num (j + 1)) (k := 3) (e ▸ rfl) (by simp) (a.mono (fun _ _ u => ⟨u.1, u.2.1,
          u.2.2.elim (fun e => e ▸ still _ _) fun ⟨x, o, l, e⟩ => e ▸ writes_mono (writes_one l o) (by decide)⟩) le_rfl)).after (k := 5) rfl))
          (by rw [fee]; unfold perMove; omega)
    · have a := (ask_wire (g := g) (R' := Private L P.b) (.inr z)).after (v := pair (code (.inr z : ShortLived.Move (Pad P.b) (Mat × Pad P.b) ⊕ _)) t) (c' := .fst) (k := 1) rfl
      have b : Ex lib 0 (wire (Private L P.b) g) _ ((·, s) <$> _) (fun y w => sized (2 ^ 17) (α := Priv.Ans z) y.1 w.fst ∧ memory y.2 w.snd ∧
          (Shape.table (num 0) slot).Writes keyBits t.fst w.snd.fst (0 * 30000)) (.pair (.comp .ask .fst) .snd)
          (2 + (code z).size + 1 + toll g (2 + (code z).size + 1) + 1 + 1 + 2) :=
        ⟨(a.out.maps (·, s) fun r => (pair r.1 t, r.2 + 1 + 1)).mono (by
          rintro _ _ j ⟨o, z, ⟨p, p'⟩, rfl, rfl⟩; exact ⟨⟨⟨p.1, p.2.trans (by decide)⟩, hs, still _ _⟩, (show z.2 + 1 + 1 + j = z.2 + j + 2 by omega).trans_le (Nat.add_le_add_right p' 2)⟩)⟩
      refine close (ex_pos (w := num 1) (k := 3) rfl (by simp) b) ?_
      have := toll_over g (code z).size; have := toll_up g (show 2 + (code z).size + 1 ≤ (code z).size + 1088 by omega)
      change _ + (2 + (code z).size + 1 + toll g (2 + (code z).size + 1) + 1 + 1 + 2) + 1 + 1 + 0 * Γ ≤ toll (above g) (code z).size; omega

/-! ## Queries -/
variable (g) in
def tableQuery (d : Desk P (stock L)) (T : Written) : (y : Point (stock L).PK P.b) → Prog _ (Private L P.b) y.Ans
  | .h x => among P L g ((prices g).overlay T x)
  | .share h i op => cellProg d.shareCells (h, i, op) (call (R := Private L P.b) (.inr (.shareDig h i op))) fun e => call (R := Private L P.b) (.inr (.sharePad h i e))
  | .nonce h i op => cellProg d.nonceCells (h, i, op) (call (R := Private L P.b) (.inr (.nonceDig h i op))) fun e => call (R := Private L P.b) (.inr (.noncePad h i e))
  | .list C => call (R := Private L P.b) (.inr (.list C)) | .key h S ds s τ => call (R := Private L P.b) (.inr (.key h S ds s τ))
  | .turn k => call (R := Private L P.b) (.inr (.turn k)) | .spin k mu s ds => call (R := Private L P.b) (.inr (.spin k mu s ds))
omit [Ok P] in
theorem query_served (sis : Bool) (a) (y : Point (stock L).PK P.b) (d : Desk P (stock L)) (s : Mem (signer P).cap) :
    (coreHost P (stock L) U u a (.point y) d).serve (under P L g sis) s = (fun r => ((r, d), s)) <$> tableQuery g d s.2.1 y := by
  have e : coreHost P (stock L) U u a (.point y) d = (·, d) <$> answerG P (stock L) d y := (bind_bind ..).trans (by cases y <;> rfl)
  rw [e, Common.serve_map]
  cases y
  case h x => exact (congrArg _ ((Common.serve_call ..).trans ((congrArg (Prog.via _) (Common.via_map ..)).trans (Common.via_map ..)))).trans (bind_bind ..)
  case share h i op => simp only [answerG, tableQuery, cellProg]; cases d.shareCells (h, i, op) <;> rfl
  case nonce h i op => simp only [answerG, tableQuery, cellProg]; cases d.nonceCells (h, i, op) <;> rfl
  all_goals rfl
omit [Ok P] in
theorem run_kindIs (i j : ℕ) (y t : Val) : run lib (kindIs i) (pair (pair (num 0) (pair (num j) y)) t) =
    pure (num (if num j = num i then 1 else 0), 5 + (i.size + 1) + 1 + (j.size + 1 + (i.size + 1)) + 1) := rfl
omit [Ok P] in
theorem kindIs_no {i j : ℕ} (h : j ≠ i) (y t : Val) : run lib (kindIs i) (pair (pair (num 0) (pair (num j) y)) t) =
    pure (num 0, 5 + (i.size + 1) + 1 + (j.size + 1 + (i.size + 1)) + 1) := by rw [run_kindIs, if_neg fun x => h (num.inj x)]
omit [Ok P] in
theorem side_ex (z : Priv (stock L).PK P.b) : Ex lib 0 (wire (Private L P.b) g) (code z) (call (R := Private L P.b) (.inr z)) (sized (2 ^ 16)) askSide
    (toll g ((code z).size + 3) + (code z).size + 8) :=
  ((ask_wire (R' := Private L P.b) (.inr z)).after (c' := .pair (.num 1) .id) (k := 4) rfl).mono (fun _ _ => id) (by
    have := toll_up g (show 2 + (code z).size + 1 ≤ (code z).size + 3 by omega); change 2 + (code z).size + 1 + toll g (2 + (code z).size + 1) + 4 + 1 ≤ _; omega)
theorem table_ex {d : Desk P (stock L)} {T : Written} {k : ℕ} {tbl rest t t' rest' : Val} (h : Tbl k T tbl) (h₁ : cells 23 d.shareCells t) (h₂ : cells P.b d.nonceCells t')
    (y : Point (stock L).PK P.b) : Ex lib 0 (wire (Private L P.b) g) (pair (code (.point y : Move P (stock L))) (pair (pair tbl rest) (pair (pair t t') rest')))
      (tableQuery g d T y) (sized (2 ^ 16)) tableAns (queryFee g (code (.point y : Move P (stock L))).size) := by
  have s₂ : Nat.size 2 = 2 := by decide
  have s₅ : Nat.size 5 = 3 := by decide
  have s₇ : Nat.size 7 = 3 ∧ Nat.size 8 = 4 ∧ Nat.size 9 = 4 ∧ Nat.size 10 = 4 := by decide
  have fits {c n} {p : Prog _ (Private L P.b) y.Ans} (e : Ex lib 0 (wire (Private L P.b) g) (pair (code (.point y : Move P (stock L))) (pair (pair tbl rest) (pair (pair t t') rest'))) p asCode c n) :=
    e.mono (r₁ := sized (2 ^ 16)) (fun r w u => ⟨u, by rw [show w = code r from u]; exact (onPoints P L 0).fits y r⟩) le_rfl
  have side (z : Priv (stock L).PK P.b) (j : ℕ) (w : Val) (hj : j + 1 < 8) (e : code z = pair (num (j + 1)) w) (a : j + 1 ≠ 2) (b : j + 1 ≠ 5) :
      Ex lib 0 (wire (Private L P.b) g) (pair (pair (num 0) (pair (num (j + 1)) w)) (pair (pair tbl rest) (pair (pair t t') rest'))) (call (R := Private L P.b) (.inr z))
        (sized (2 ^ 16)) tableAns (queryFee g (1 + (code z).size + 1)) := by
    have : (j + 1).size ≤ 3 := Nat.size_le.2 hj
    have := toll_up g (show (code z).size + 3 ≤ 1 + (code z).size + 1 + 2 ^ 10 by omega)
    exact (ex_pos (w := num (j + 1)) (k := 5) rfl (by simp) (ex_zero (kindIs_no a _ _)
      (ex_zero (kindIs_no b _ _) ((side_ex z).after (k := 3) (e ▸ rfl))))).mono (fun _ _ => id) (by unfold queryFee; omega)
  cases y
  case h x =>
    have a := ex_among (P := P) (L := L) (Short.hash_move (O := prices g) (S := signer P) (rest := rest) h x)
    have := toll_up g (show 1 + (code x).size + 1 ≤ 1 + (1 + (code x).size + 1) + 1 + 2 ^ 10 by omega)
    exact (ex_zero (k := 5) rfl (a.after (k := 7) rfl)).mono (fun _ _ => id) (by
      change _ + (toll g (1 + (code x).size + 1) + 4 * (1 + (code x).size + 1) + _ + _ + _) + _ ≤ queryFee g (1 + (1 + (code x).size + 1) + 1); unfold queryFee; omega)
  case share h i op =>
    let m := (code (h, i, op)).size
    have a := cellRead_ex (dig := 7) (pad := 8) (n := toll g (m + 700) + m + 20) (n' := toll g (m + 700) + m + 600) h₁ (h, i, op)
      ((side_ex (P := P) (L := L) (g := g) (.shareDig h i op)).mono (fun _ _ u => u.1) (by
        have := toll_up g (show Nat.size 7 + 1 + m + 1 + 3 ≤ m + 700 by omega)
        change toll g (Nat.size 7 + 1 + m + 1 + 3) + (Nat.size 7 + 1 + m + 1) + 8 ≤ _; omega))
      fun e => (side_ex (P := P) (L := L) (g := g) (.sharePad h i e)).mono (fun _ _ u => u.1) (by
        have b : (code (h, i, e)).size ≤ m + 514 := by
          have := dig_size e; change (code h).size + ((code i).size + (code e).size + 1) + 1 ≤ (code h).size + ((code i).size + (code op).size + 1) + 1 + 514; omega
        have := toll_up g (show Nat.size 8 + 1 + (code (h, i, e)).size + 1 + 3 ≤ m + 700 by omega)
        change toll g (Nat.size 8 + 1 + (code (h, i, e)).size + 1 + 3) + (Nat.size 8 + 1 + (code (h, i, e)).size + 1) + 8 ≤ _; omega)
    have := toll_up g (show m + 700 ≤ 1 + (Nat.size 2 + 1 + m + 1) + 1 + 2 ^ 10 by omega)
    exact (fits (ex_pos (w := num 2) (k := 5) rfl (by simp) (ex_pos (run_kindIs 2 2 _ _) (by simp) (a.after (k := 13) rfl)))).mono (fun _ _ => id) (by
      change _ ≤ queryFee g (1 + (Nat.size 2 + 1 + m + 1) + 1); unfold queryFee; omega)
  case nonce h i op =>
    let m := (code (h, i, op)).size
    have a := cellRead_ex (dig := 9) (pad := 10) (n := toll g (m + 700) + m + 20) (n' := toll g (m + 700) + m + 600) h₂ (h, i, op)
      ((side_ex (P := P) (L := L) (g := g) (.nonceDig h i op)).mono (fun _ _ u => u.1) (by
        have := toll_up g (show Nat.size 9 + 1 + m + 1 + 3 ≤ m + 700 by omega)
        change toll g (Nat.size 9 + 1 + m + 1 + 3) + (Nat.size 9 + 1 + m + 1) + 8 ≤ _; omega))
      fun e => (side_ex (P := P) (L := L) (g := g) (.noncePad h i e)).mono (fun _ _ u => u.1) (by
        have b : (code (h, i, e)).size ≤ m + 514 := by
          have := dig_size e; change (code h).size + ((code i).size + (code e).size + 1) + 1 ≤ (code h).size + ((code i).size + (code op).size + 1) + 1 + 514; omega
        have := toll_up g (show Nat.size 10 + 1 + (code (h, i, e)).size + 1 + 3 ≤ m + 700 by omega)
        change toll g (Nat.size 10 + 1 + (code (h, i, e)).size + 1 + 3) + (Nat.size 10 + 1 + (code (h, i, e)).size + 1) + 8 ≤ _; omega)
    have := toll_up g (show m + 700 ≤ 1 + (Nat.size 5 + 1 + m + 1) + 1 + 2 ^ 10 by omega)
    exact (fits (ex_pos (w := num 5) (k := 5) rfl (by simp) (ex_zero (kindIs_no (i := 2) (j := 5) (by decide) _ _) (ex_pos (run_kindIs 5 5 _ _) (by simp) (a.after (k := 13) rfl))))).mono
      (fun _ _ => id) (by change _ ≤ queryFee g (1 + (Nat.size 5 + 1 + m + 1) + 1); unfold queryFee; omega)
  case list C => exact side (.list C) 0 _ (by decide) rfl (by decide) (by decide)
  case key h S ds s τ => exact side (.key h S ds s τ) 2 _ (by decide) rfl (by decide) (by decide)
  case turn k => exact side (.turn k) 3 _ (by decide) rfl (by decide) (by decide)
  case spin k mu s ds => exact side (.spin k mu s ds) 5 _ (by decide) rfl (by decide) (by decide)

/-! ## The solvers -/
omit [Ok P] in
theorem keys_served {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (f : Bytes → Prog Q R Out) (f' : Bytes → Prog Q' R' Out) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    ∀ n, (each n fun _ => (stock L).keygen.via f).serve h s = (·, s) <$> each n fun _ => (stock L).keygen.via f'
  | 0 => rfl
  | n + 1 => by
    simp only [each, Common.serve_seq, _root_.map_bind, show ((stock L).keygen.via f).serve h s = (·, s) <$> (stock L).keygen.via f' from rfl, bind_map_left, keys_served f f' h s n]
    rfl
/-- The layer, before its private functions are drawn aside. -/
def inner (n U u : ℕ) (A : Adversary P (stock L)) (a : Rho × Mat) : _root_.Nilas.Low P (stock L) (Bytes × List Sig) := do
  let keys := List.ofFn (← each n fun _ => (stock L).keygen.via fun y => core P (stock L) (.hash y))
  let r ← (A (a, keys.map (·.1))).serve (coreHost P (stock L) U u a) (fresh keys)
  pure (formatted r.1.ctx r.1.M, r.1.sigs)
variable [Data α'] [Nonempty α'] [Faithful α']
theorem lattice_program (hC : CoreCode P) (hL : L < 2 ^ 16) (hn : n < 2 ^ 32) (hU : U < 2 ^ 64) (hu : u < U) (sis : Bool) {a b : Code}
    {first : (g : ℕ) → Instance → Prog (prices g).Q (prices g).R ((Rho × Mat) × Mem (signer P).cap)}
    {last : (g : ℕ) → Bytes × List Sig → Mem (signer P).cap → Prog (prices g).Q (prices g).R α'} (sa : a.size ≤ 15000000) (sb : b.size ≤ 50000)
    (h : ∀ g i, Ex (prices g).library 0 (prices g).port (code i) (first g i) (both (sized (2 ^ 18)) memory) a (P.cap * 2 ^ 36 + 2 ^ 41 + 2 ^ 14 * toll g (2 ^ 11)))
    (h' : ∀ g y s w, memory s w → Ex (prices g).library 0 (prices g).port (pair (code y) w) (last g y s) (sized 50000) b (closing (prices g) y.2.length (code y).size)) :
    ∃ M : Reduction, M.size ≤ 2 ^ 25 ∧ ∀ g qS c m w o (A : Player L P), let x : Caps := ⟨n, qS, U, c, m, w, o⟩; Capped A x →
      Runs (Private L P.b) g M Instance α' A x (fun _ => true) 2 (Reads L P (Private L P.b) g M x) ∧ ∀ i, ∃ Y, Ladder.Same Y ((around (Private L P.b) g M Instance α').run A i) ∧
        aside Priv.law Y = (first g i >>= fun y => (toCore P (stock L) n U u (rival A) y.1).serve (hostBy (prices g) (signer P) sis) y.2 >>= fun r => last g r.1 r.2).via (alone g) := by
  obtain ⟨desk, start, core, s₁, s₂, split, begins, plays⟩ := hC L hL U hU u hu
  have : Sized a 15000000 := ⟨sa⟩; have : Sized b 50000 := ⟨sb⟩; have : Sized start 200 := ⟨s₁⟩; have : Sized core (2 ^ 21) := ⟨s₂⟩
  have : Sized (signerCode P sis) 31000 := ⟨(Short.size_hostCode _ _).trans (by have := Sized.out (c := (Short.enc_made (Ok.b (P := P)).2).code); have := Sized.out (c := (Short.point_made (Ok.b (P := P)).2 (Ok.R (P := P))).code); omega)⟩
  let M : Reduction := ⟨.comp (.comp (.comp (.pair (.pair (.comp .fst (.comp .snd (.comp .fst .fst))) (.comp .fst .snd)) (.pair (.comp .snd (.comp .snd (.comp .fst .fst)))
      (.comp start (.pair (.comp world_made.code (.comp .fst (.comp .snd (.comp .fst .fst)))) (.comp .snd .snd))))) (.pair .id (.comp (ring_made n hn).code .snd)))
      (.pair .id (drawn_made n hn).code)) (.pair .id a), tableAns,
    .comp (.pair (.comp .fst .fst) (.pair .snd (.comp .snd .fst))) (.comp (.serve core (lowCode (signerCode P sis))) (.pair (.pair .fst (.comp .snd .snd)) (.comp .fst .snd))),
    .comp b (.pair (.pair message_made.code (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))))) (.comp .fst .snd))⟩
  refine ⟨M, ?_, fun g qS c m w o A => ?_⟩
  · unfold M lowCode
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  intro x hA
  let S : Rep ((Rho × Mat) × Desk P (stock L) × Mem (signer P).cap) := fun s w => (∃ v v', w = pair v v') ∧ memory s.2.2 w.fst ∧ desk s.1 s.2.1 w.snd
  let H (k : Rho × Mat) (y : Move P (stock L)) (s : Desk P (stock L) × Mem (signer P).cap) :=
    (fun r => (r.1.1, r.1.2, r.2)) <$> (coreHost P (stock L) U u k y s.1).serve (under P L g sis) s.2
  have move (Γ : ℕ) (y : Move P (stock L)) (s) (t : Val) (hy : ¬ y.isOracle) (hs : S s t) : Ex lib 0 (wire (Private L P.b) g) (pair (code y) t)
      ((fun r => (seen y r.1, s.1, r.2)) <$> H s.1 y s.2) (fun r z => both (sized (replyBits U y)) S r z ∧
        (twin P.b).Writes keyBits t.snd.fst z.snd.snd.fst ((if isCorrupt y then U * (P.cap + 1) else 1) * (2 ^ 18 - 4) + 2) ∧
        ∃ i, i * Γ ≤ coreFee (above g) (2 ^ 31 + toll g (2 ^ 15) + Γ) L (code y).size + (if isCorrupt y then U * ((P.cap + 1) * 2 ^ 30) else 0) ∧
          (Shape.table (num 0) slot).Writes keyBits t.fst.fst z.snd.fst.fst (i * 60000)) M.host
      (coreFee (above g) (2 ^ 31 + toll g (2 ^ 15) + Γ) L (code y).size + 30 + if isCorrupt y then U * ((P.cap + 1) * 2 ^ 30) else 0) := ⟨by
    change Sim _ _ _ _ (Prog.bind (Prog.bind (run lib (.serve core _) (pair (pair (code y) t.snd) t.fst)) _) _)
    rw [run_serve]
    refine ((((Sim.serve (low_hosts sis Γ t.fst.fst) (plays (above g) _ s.1 s.2.1 t.snd y hy hs.2.2).out s.2.2 t.fst 0 0
      ⟨hs.2.1, 0, (Nat.zero_mul _).symm, ∅, fun _ _ _ => rfl, by simp [apart_self]⟩).maps _ _).right' _).right' _).left _ ?_
    rintro _ _ j ⟨_, ⟨_, ⟨r, z, ⟨j₁, _, ⟨⟨p₁, p₂, p₃⟩, p₄⟩, ⟨p₅, i, rfl, p₇⟩, p₆⟩, rfl, rfl⟩, rfl⟩, rfl⟩
    exact ⟨⟨⟨p₁, ⟨_, _, rfl⟩, p₅, p₂⟩, p₃, i, by omega, p₇⟩, by simp only; omega⟩⟩
  let F (i : Instance) := among P L g (first g i) >>= fun y => (fun f => ((y.1, (List.ofFn f).map (·.1)), y.1, fresh (P := P) (List.ofFn f), y.2)) <$>
    each n fun _ => (stock L).keygen.via fun z => left Priv.Ans z
  have opening (i : Instance) : Ex lib 0 (wire (Private L P.b) g) (code i) (F i) (fun r z => both (sized ((n + 2) * 2 ^ 19)) S r z ∧ z.snd.snd.fst = pair (num 0) (num 0)) M.first
      (P.cap * 2 ^ 36 + 2 ^ 41 + 2 ^ 14 * toll g (2 ^ 11) + n * 2 ^ 30 + 2 ^ 20) :=
    (ex_bind' (ex_among (h g i)) fun y => Ex.mapBy ((drawn_made n hn).spec L _ _ _ _ _) fun f =>
      (evAfter (c' := .snd) ((ring_made n hn).spec lib L f.a f.w f.ok) rfl).keep fun z p => by
        have wd := evAfter (v := pair (pair (pair (code i) y.w) f.w) z) (c' := .comp .fst (.comp .snd (.comp .fst .fst))) (k := 7) (world_made.spec lib y.a.1) (by rw [← y.ok.1.1]; rfl)
        have dk := wd.via (⟨_, _, rfl, p.2, le_rfl⟩ : Ev lib (pair (pair (pair (code i) y.w) f.w) z) (List.ofFn f.a) keyring (.comp .snd .snd) 3) (begins _ _)
        exact (((⟨pair y.w.fst z.fst, _, rfl, rfl, le_rfl⟩ : Ev lib (pair (pair (pair (code i) y.w) f.w) z) () (fun _ w => w = pair y.w.fst z.fst) _ 11).two
          ((⟨y.w.snd, _, rfl, rfl, le_rfl⟩ : Ev lib (pair (pair (pair (code i) y.w) f.w) z) () (fun _ w => w = y.w.snd) _ 7).two dk)).as
          fun _ ⟨_, _, e₁, e₂, _, _, e₃, e₄, e₅⟩ => by
            subst e₁ e₂ e₃ e₄
            exact ⟨⟨⟨by rw [y.ok.1.1, p.1.1]; rfl, by have := y.ok.1.2; have := p.1.2; change y.w.fst.size + z.fst.size + 1 ≤ (n + 2) * _; omega⟩,
              ⟨_, _, rfl⟩, y.ok.2, e₅.1⟩, e₅.2⟩)).mono (fun _ _ => id) (by omega)
  let wrote (y : Move P (stock L)) := 2 ^ 17 + (if isCorrupt y then U * (P.cap + 1) else 1) * 2 ^ 18
  let ok (s : Val) := (Quickly L P (Private L P.b) g M s ∧ Passes g M (tables P.b) [1, 3, 4, 6] below s ∧
    (∀ a ℓ, Wired hashLent a g M (tables P.b) (hashQuery ℓ) (fun d => lookUnits a g ℓ (d.cut 2050) + 20) s) ∧
    KeptTable (prices g).library g M (tables P.b) (.comp .fst .fst) (fun x => code (.point (.h x) : Move P (stock L))) s ∧
    (∀ a ℓ, Wired (cellLent P.b) a g M (tables P.b) (cellQuery 2 ℓ) (fun d => cellUnits 25 1 a g ℓ (depth 1536 d.snd)) s) ∧
    ∀ a ℓ, Wired (cellLent P.b) a g M (tables P.b) (cellQuery 5 ℓ) (fun d => cellUnits P.b 0 a g ℓ (depth 1536 d.snd)) s) ∧
    ∀ y : Move P (stock L), ¬ y.isOracle → Ends (Private L P.b) (prices g).library (2 ^ 16) (fun r _ => (tables P.b).Writes keyBits s r.1.snd (wrote y))
      (run (prices g).library M.host (pair (code y) s)) 0
  have cb : cellBits = 32768 := rfl
  have C := certify (g := g) (R' := Private L P.b) (x := x) (M := M) (S := S) (b := 50000) (C := U * ((P.cap + 1) * 2 ^ 30))
    (n₀ := P.cap * 2 ^ 36 + 2 ^ 41 + 2 ^ 14 * toll g (2 ^ 11) + n * 2 ^ 30 + 2 ^ 20) (first := F)
    (host := fun y s => (fun r => (seen y r.1, s.1, r.2)) <$> H s.1 y s.2) (last := fun y s => among P L g (last g (formatted y.ctx y.M, y.sigs) s.2.2))
    (fee := fun j => coreFee (above g) (2 ^ 31 + toll g (2 ^ 15) + 0) L j + 30) (out := fun j => Short.perSig (prices g) (3 * j + 17) + (330100 + 2 * (3 * j + 17)))
    (out' := fun j => 48 * j + 9002000) (ok := ok) (fun i => (opening i).mono (fun _ _ u => u.1) le_rfl)
    (fun y s t hs => by
      obtain ⟨⟨_, _, rfl⟩, ⟨tbl, pw, dw, rfl, h1, -⟩, hd⟩ := hs
      obtain ⟨t₁, t₂, rest, rfl, c₁, c₂⟩ := split _ _ _ hd
      refine ⟨tableQuery g s.2.1 s.2.2.2.1 y, ?_, table_ex h1 c₁ c₂ y⟩
      exact (congrArg (fun p => (fun r => (seen (.point y) r.1, s.1, r.2)) <$> ((fun r => (r.1.1, r.1.2, r.2)) <$> p)) (query_served sis s.1 y s.2.1 s.2.2)).trans
        (by simp only [Functor.map_map]; rfl))
    (fun y s t hy hs => (move 0 y s t hy hs).mono (fun _ _ u => u.1) le_rfl)
    (fun y s t hs => by
      have := parts y
      obtain ⟨v, k, e₁, e₂, e₃⟩ := (message_made.spec lib L y t).out
      have sz : (code (formatted y.ctx y.M, y.sigs)).size ≤ 3 * (code y).size + 17 := by
        have := e₂.2; rw [e₂.1] at this; change (code (formatted y.ctx y.M)).size + (code y.sigs).size + 1 ≤ _; omega
      refine ((ex_among (h' g (formatted y.ctx y.M, y.sigs) s.2.2 t.fst hs.2.1)).after (k := k + 11 + 1 + 3 + 1) (by
        simp only [run]; change Prog.bind (Prog.bind (run lib message_made.code _) _) _ = _; rw [e₁, e₂.1]; rfl)).mono (fun _ _ u => ⟨u.1, u.2.trans (by omega)⟩) ?_
      have a₁ : Short.perSig (prices g) (code (formatted y.ctx y.M, y.sigs)).size ≤ Short.perSig (prices g) (3 * (code y).size + 17) := by
        have := Nat.mul_le_mul_left (prices g).slope sz; unfold Short.perSig; omega
      have a₂ := Nat.mul_le_mul (show y.sigs.length + 1 ≤ (y.sigs.length + 1) ^ 2 from Nat.le_self_pow two_ne_zero _) a₁
      have a₃ := Nat.mul_le_mul (show y.sigs.length ≤ (y.sigs.length + 1) ^ 2 by nlinarith) (show 330100 + 2 * (code (formatted y.ctx y.M, y.sigs)).size ≤ 330100 + 2 * (3 * (code y).size + 17) by omega)
      unfold closing; rw [Nat.mul_add ((y.sigs.length + 1) ^ 2)]; dsimp only; omega)
    (fun s t hs q => by
      have mv := fun Γ y hy => move Γ y s t hy hs
      obtain ⟨⟨_, _, rfl⟩, ⟨tbl, pw, dw, rfl, h1, -⟩, hd⟩ := hs
      obtain ⟨t₁, t₂, rest, rfl, c₁, c₂⟩ := split _ _ _ hd
      have holds := tables_hold (rest := pair pw dw) (rest' := rest) h1 c₁ c₂
      refine ⟨⟨q, passes_table rfl holds, fun a => wired_table_hash rfl h1 holds, kept_hash rfl h1 holds, fun a => wired_share rfl holds, fun a => wired_nonce Ok.b rfl holds⟩, fun y hy => ?_⟩
      let Γ := coreFee (above g) (2 ^ 31 + toll g (2 ^ 15)) L (code y).size + (if isCorrupt y then U * ((P.cap + 1) * 2 ^ 30) else 0) + 1
      refine Ends.mono ?_ (ends_of (mv Γ y hy) 0)
      rintro r - ⟨z, ⟨-, wr, i, few, wr'⟩, -⟩
      have two : i ≤ 2 := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (a := Γ) (by simp only [Γ, coreFee] at few ⊢; omega))
      have pos : 1 ≤ if isCorrupt y then U * (P.cap + 1) else 1 := by split_ifs; exacts [Nat.mul_pos (by omega) P.cap.succ_pos, le_rfl]
      refine ⟨120001, by simp only [wrote]; omega, ⟨120000, by decide, writes_mono wr' (by omega), trivial⟩, _, ?_, wr, trivial⟩
      simp only [wrote]; rw [Nat.mul_sub]; omega)
    (fun a b h => by have := toll_up (above g) (Nat.add_le_add_right h (2 ^ 19)); simp only [coreFee]; omega)
    (fun a b h => by have := Nat.mul_le_mul_left (prices g).slope (show 3 * a + 17 ≤ 3 * b + 17 by omega); simp only [Short.perSig]; omega)
    (fun a b h => by beta_reduce; omega)
    (by
      rw [Nat.add_assoc ((x.m + 1) ^ 2 * _), Nat.add_assoc ((x.m + 1) ^ 2 * _)]
      refine steps_of (by change _ + n * _ + _ + _ ≤ _ + n * _; omega) ?_ le_rfl ?_ (by nlinarith)
      · have := toll_above g (2 ^ 11); have := toll_above g (x.w + 2 ^ 19); have := toll_above g (2 ^ 13)
        have : toll g (2 ^ 15) ≤ 2 * toll g (2 ^ 11) := by rw [toll_is, toll_is]; omega
        have := Nat.mul_le_mul_left L (show 2 ^ 30 + 2 ^ 22 + 2 ^ 3 * toll (above g) (2 ^ 13) ≤ 2 ^ 31 + 2 ^ 5 * toll g (2 ^ 13) by omega)
        unfold coreFee; omega
      · have a := toll_ge (prices g) rfl (40000 + 4 * (3 * x.o + 17)); have b : (prices g).fix ≤ toll g (2 ^ 11) := by rw [toll_is]; exact Nat.mul_le_mul_left g (show 2 ^ 16 / 1088 + 1 ≤ _ by omega)
        have d : toll g (40000 + 4 * (3 * x.o + 17) + 1088) + 6 * toll g (2 ^ 11) ≤ 16 * toll g (x.o + 2 ^ 19) := by
          rw [toll_is, toll_is, toll_is, Nat.mul_left_comm 6, Nat.mul_left_comm 16, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add, Nat.mul_left_comm (prices g).slope] at a
        change (prices g).fix + _ ≤ toll g _ + _ at a; simp only [Short.perSig]; omega) hA
  have full := costs_room (ok := ok) (f := wrote) (D := room P.cap x) (j := P.cap * cellBits + 5) (fun s u => u.2) C.1
    (fun i => charged_two (big := isCorrupt) (f := 3 * 2 ^ 17) (f' := U * (P.cap + 1) * 2 ^ 18) (b := 0) (fun y _ _ => by simp only [wrote]; split_ifs <;> omega) (fun _ _ => le_rfl)
      (hA i).1 (hA i).2.2.1 (hA i).2.2.2.1 (hA i).2.2.2.2)
    (by rw [← Nat.mul_assoc x.c]; change _ ≤ (P.cap + 1) * cellBits + (3 * x.qS + 2 * (x.c * (U * (P.cap + 1)))) * 2 ^ 17; rw [Nat.add_mul P.cap]; omega)
    fun i => Ends.mono (by
      rintro r - ⟨z, ⟨⟨-, -, ⟨tbl, _, _, e, h1, -, -, h4⟩, -⟩, e'⟩, -⟩
      have z₀ (u : Shape) (n) : (Shape.table (num 0) u).Writes keyBits (num 0) (num 0) n := ⟨∅, fun _ _ _ => rfl, by simp [apart_self]⟩
      refine ⟨P.cap * cellBits + 1, by omega, ⟨_, Nat.lt_succ_self _, ?_, trivial⟩, 1, by omega, ?_, trivial⟩
      · rw [e]; exact (h1.mono (h4.trans ((card_le_univ _).trans (Fintype.card_fin _).le))).2.2.2
      · rw [e']; exact ⟨0, Nat.one_pos, z₀ _ _, z₀ _ _⟩) (ends_of (opening i) 0)
  refine ⟨⟨costs_imp (fun s ⟨⟨⟨a, b, c, c', d, e⟩, f⟩, k⟩ => ⟨a, b, c, c', d, e, k, f⟩) full, pointwise_marked _ plain_table (show tableAns.simple by decide) fun _ _ => rfl⟩, fun i => ⟨_, same_of_close (O := privates L (Ok.b (P := P)).2 g) (C.2 i (size_instance i)), ?_⟩⟩
  refine .trans (congrArg (aside _) ?_) ((aside_beside Priv.law ((first g i).via (alone g)) (fun y => inner n U u (rival A) y.1)
    (fun _ x s => (hostBy (prices g) (signer P) sis x s).via (alone g)) (·.2) fun _ r => (last g r.1 r.2).via (alone g)).trans ?_)
  swap
  · simp only [Common.via_bind, Common.via_serve]; rfl
  refine (bind_bind ..).trans (congrArg (Prog.bind _) (funext fun y => ?_))
  refine .trans ?_ (congrArg (Prog.bind · _) ((Common.serve_seq ..).trans (congrArg (Prog.bind · _) (keys_served _ (fun z => left Priv.Ans z) _ _ n))).symm)
  refine (bind_bind ..).trans (.trans (congrArg (Prog.bind _) (funext fun f => ?_)) ((bind_bind ..).trans (bind_bind ..)).symm)
  refine (congrArg (Prog.bind · _) (serve_rival H y.1 (A _) _)).trans ((bind_bind ..).trans ?_)
  change _ = Prog.bind (((rival A (y.1, (List.ofFn f).map (·.1))).serve (coreHost P (stock L) U u y.1) (fresh (List.ofFn f)) >>= fun r =>
    pure (formatted r.1.ctx r.1.M, r.1.sigs)).serve (under P L g sis) y.2) _
  refine .trans ?_ (congrArg (Prog.bind · _) ((Common.serve_seq ..).trans (congrArg (Prog.bind · _) (Common.serve_serve_pair ..))).symm)
  refine .trans ?_ ((bind_bind ..).trans (bind_bind ..)).symm
  exact congrArg (Prog.bind _) (funext fun _ => rfl)
end Cost.Nilas
