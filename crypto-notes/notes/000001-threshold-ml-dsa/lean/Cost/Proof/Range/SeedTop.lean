import Cost.Proof.Range.SeedJoin
import Cost.Proof.Range.SeedLayer
import Cost.Proof.Range.SeedLaw
import Cost.Proof.Range.Back
import Cost.Proof.Range.Top
import RangeKeys.Proof.FullTop
import RangeKeys.Proof.Sampler
/-! # The counted claim on range keys with seeds -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range.Seeds
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open RangeKeys.Sampler (Blocks dealing)
open Circuit Shape
variable {F : Form} {k g : ℕ} {I' α' : Type}

instance : ∀ x : Full.Move F.G (deals F k), Faithful x.Reply
  | .base x => inferInstanceAs (Faithful x.Reply) | .draw .. => inferInstanceAs (Faithful (Blocks × (Fin 17 → Fq))) | .points .. | .seeds .. | .scores .. => ⟨fun _ _ e => code_inj e⟩
def bad (x : Caps) (y : Full.Move F.G (deals F k)) : Bool := !y.isHash && (x.w < (code y).size ∨ ¬ Neat y)
theorem charged_two {Q α : Type} {R : Q → Type} {o bad big : Q → Bool} {fee : Q → ℕ} {out : α → ℕ} {T : α → Prop} {f f' b : ℕ}
    (hf : ∀ x, ¬ o x → ¬ bad x → fee x ≤ f + if big x then f' else 0) (hb : ∀ a, T a → out a ≤ b) : ∀ {p : Prog Q R α} {n c : ℕ},
    Law.Calls (!o ·) p n → Law.Calls big p c → Law.Calls bad p 0 → Leaves T p → Charged o fee out p (n * f + c * f' + b)
  | .ret a, _, _, _, _, _, h => (hb a h).trans (Nat.le_add_left _ _)
  | .draw _ _, _, _, h, h', h'', u => fun c hc => charged_two hf hb (h c hc) (h' c hc) (h'' c hc) (u c)
  | .ask x k, n, c, ⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, u => by
    have e : bad x = false := not_bad h5
    simp only [e, Bool.toNat_false, Nat.sub_zero] at h6
    have ih (r) := charged_two hf hb (h2 r) (h4 r) (h6 r) (u r)
    change ite _ _ _
    split_ifs with hx
    · exact fun r => (ih r).mono (Nat.add_le_add_right (add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le ..)) (Nat.mul_le_mul_right _ (Nat.sub_le ..))) _)
    · simp only [hx, Bool.not_false, Bool.toNat_true] at h1 ih
      have := hf x hx (by simp [e])
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      cases v : big x <;> simp only [v, Bool.toNat_true, Bool.toNat_false, Nat.sub_zero, Nat.add_sub_cancel, if_true, Bool.false_eq_true, if_false] at this h3 ih
      · exact ⟨by rw [Nat.succ_mul]; omega, fun r => (ih r).mono (by rw [Nat.succ_mul]; omega)⟩
      · obtain ⟨c, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
        exact ⟨by rw [Nat.succ_mul, Nat.succ_mul]; omega, fun r => (ih r).mono (by rw [Nat.add_sub_cancel, Nat.succ_mul, Nat.succ_mul]; omega)⟩
variable [Fine F]
theorem given_size (i : (Rho × Mat) × Keys F.G) : (code i).size ≤ wide F := by
  have := size_seed i.1; have : (code (α := Fin F.N → Instance) i.2).size ≤ F.N * (2 ^ 18 + 1) + 1 := Nilas.size_fn fun i => size_instance _
  have : (F.N + 1) * 2 * 2 ^ 18 ≤ wide F := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  change (code i.1).size + (code (α := Fin F.N → Instance) i.2).size + 1 ≤ _; omega
abbrev Layered (E : Fin F.G.f ↪ Party F.G) (S : Rep (Noted F.G (deals F k))) (N : Reduction) : Prop := ∀ W b (f : Move F.G → ℕ) τ ζ, wide F ≤ b → (∀ i : (Rho × Mat) × Keys F.G, (code i).size ≤ b) →
      Over (movePort (fun _ : Draw F.G => Blocks × (Fin 17 → Fq)) (Move.isHash (G := F.G)) (Range.Fit W) Shows b f τ ζ) N (layer E S) Full.Move.isHash (Fit W) (fun _ _ => True)
      (.node (.table (num 0) seeded) (known (num 0))) ⟨2 ^ 47 + 2 ^ 30, b, 0, (F.N * F.Λ + 1) * 2 ^ 23⟩ 1
      (fun y => sends f y + F.Λ * 2 ^ 32 + 2 ^ 29 + 2 ^ 6 * W + if isSeeds y then F.N * F.Λ * 2 ^ 39 else 0) (fun _ => 10) Eq fun s => #{e | s.1.shown e ≠ none} * 2 ^ 22 + 1
/-- The layer over a solver runs within the steps of the claim. -/
theorem seeded_runs (hΛ : 2 ≤ F.Λ) {Q' : Type} {R' : Q' → Type} [Data Q'] [∀ x, Data (R' x)] [Faithful Q'] [Data I'] [Data α'] [Nonempty α'] [Faithful α'] {more : Val → ℕ}
    {M N : Reduction} {P : Base F.G I' Q' R' α'} {φ : Shape} {n₀ f w room z : ℕ} {out} {lo : Draw F.G → Prog Q' R' (Blocks × (Fin 17 → Fq))} {c : Code} {E : Fin F.G.f ↪ Party F.G}
    {S : Rep (Noted F.G (deals F k))} {x : Caps} {Λ : Lent} {ok : Val → Prop} {A : Full.Adversary F.G (deals F k)} (hA : Capped A x)
    (C : Cert (wireAt (2 ^ 21) R' g more) M P Move.isHash (Range.Fit x.w) Shows φ ⟨n₀, wide F, 2 ^ 17, w⟩ (fun _ => f) (fun y => queryFee g (code y)) out fun _ => room)
    (B : Budget F g x.w z n₀ f out) (hc : ∀ z, Ex lib 0 (wireAt (2 ^ 21) R' g more) (pair (num 1) (code z)) (lo z) asCode c (1482 * g + 2000))
    (hφ : ∀ t, φ.Writes keyBits t t w) (hw : w ≤ ((F.N + 2) * F.Λ + 2 ^ 8) * 2 ^ 19) (hS : ∀ s w, S s w → ∃ t rest, w = pair t rest ∧ seeds (.plain F.view) s.1.shown t)
    (D : Layered E S N)
    (fr : ∀ a t, Lays Λ a g (.comp c (.pair (.num 1) (.pair (.num 3) .fst))) (.node fields t) (answer 1280 1536) 40 (fun d => calling g (span 1280 1536 d)) fun _ => .all)
    (holds : ∀ s t, P.S s t → (φ.fill t).Holds t) (hok : ∀ s v t, P.S s t → ((atop φ).fill (pair v t)).Holds (pair v t) →
      Seeded F k R' g (library g more) (stacked N M isQuery c (seedAns M.ans c)) φ Λ room x (pair v t) → ok (pair v t)) :
    let K := stacked N M isQuery c (seedAns M.ans c)
    K.Costs I' α' R' (library g more) Full.Move.isHash (2 ^ 21) (wide F) A (2 ^ 18) (steps F g x + x.qS * z) ok ∧ ∀ i : I', (code i).size ≤ 2 ^ 18 →
      Close (2 ^ 21) 0 (((layer E S).on P lo).run A i) ((around R' (library g more) K I' α').run A i) := by
  have : Nonempty (Forgery F.G) := some_leaf (A (Classical.arbitrary _))
  obtain ⟨j, b₁, b₂, b₃⟩ := B
  have hN := (ranges (F := F)).1
  refine (seeded_at (V := F.view) C hc hφ hS (D _ _ _ _ _ le_rfl given_size)).sound (bad := bad x) (D := room + (F.U * F.N * F.Λ + 1) * 2 ^ 22)
    (N := x.qS * (f + F.Λ * 2 ^ 32 + 2 ^ 29 + 2 ^ 6 * x.w + 30 + x.w) + x.c * (F.N * F.Λ * 2 ^ 39) +
      (j + (x.m + 1) ^ 2 * (2 ^ 31 + 2 ^ 9 * x.o + 2 ^ 4 * toll g (x.o + 2 ^ 19)) + 2 * x.o + 60))
    (by have := Nat.mul_le_mul (show 2 ≤ F.N + 1 by omega) (show 4 ≤ F.Λ + 2 by omega); change 2 ^ 21 ≤ (F.N + 1) * (F.Λ + 2) * 2 ^ 18; omega)
    (fun s t _ => by
      have : #{e | s.1.1.shown e ≠ none} ≤ F.U * F.N * F.Λ := (card_le_univ _).trans (by simp [Nat.mul_assoc])
      omega)
    (fun y hy hb => by simpa [bad, hy, Fit, and_comm] using hb) (fun s t hst q st => ?_) ?_ fun i => ⟨(hA.2 i).2.1, charged_two (big := isSeeds) (bad := bad x)
      (T := fun a => a.sigs.length ≤ x.m ∧ (code a).size ≤ x.o) (fun y hy hb => by
        have : (code y).size ≤ x.w := by simp [bad, hy] at hb; exact hb.1
        have : sends (fun _ => f) y ≤ f := by cases y <;> simp [sends]
        omega)
      (fun a u => by have := b₃ a x.m x.o u.1 u.2; have := u.2; omega) (hA.1.1 i) (hA.2 i).1 (hA.2 i).2.1 (leaves_and (hA.1.2 i) (hA.2 i).2.2)⟩
  · obtain ⟨u, v, e, h₁, h₂⟩ := hst
    obtain ⟨t₁, rest, rfl, h₃⟩ := hS _ _ h₁
    subst e
    have hs := holds_atop (rest := rest) h₃ (holds _ _ h₂)
    refine hok _ _ _ h₂ hs ⟨fun y hy => Ends.mono (fun r n u => ⟨u.1.trans ?_, u.2⟩) (q y hy), fun a => wired_draw rfl hs (fr a), st.1, fun y hy =>
      Ends.mono (fun _ _ u => writes_le u (by have := Nat.mul_le_mul_right F.Λ (Nat.le_add_right F.N 2); beta_reduce; dsimp only; omega)) (st.2 y ⟨hy.1, hy.2.2, hy.2.1⟩)⟩
    rcases y with y | ⟨l, σ⟩ | _ | _ | _ <;> try cases hy
    · have := toll_mono g (show (code y).size + 16 ≤ 1 + (code y).size + 1 + 16 by omega)
      change (if num 0 = num 1 then _ else queryFee g (code y) + 12) + (1 + (code y).size + 1) ≤ toll g (1 + (code y).size + 1 + 16) + 6 * (1 + (code y).size + 1) + 2 ^ 16 + 16 +
        if num 0 = num 1 then _ else if (code y).fst = num 1 then 64 * g else 0
      rw [if_neg (by simp), if_neg (by simp), queryFee]; omega
    · have : g * 2 ≤ toll g ((code (.draw l σ : Full.Move F.G (deals F k))).size + 16) := Nat.mul_le_mul_left g (by omega)
      beta_reduce; rw [queryFees, if_pos (by rfl), if_pos (by rfl)]; omega
  · have := Nat.mul_le_mul_left x.qS (show f + F.Λ * 2 ^ 32 + 2 ^ 29 + 2 ^ 6 * x.w + 30 + x.w ≤ perMove F g x.w + (F.Λ * 2 ^ 32 + 2 ^ 30 + 2 ^ 7 * x.w) + z by omega)
    rw [Nat.mul_add x.qS _ z, Nat.mul_add x.qS (perMove F g x.w)] at this
    simp only [steps, Range.steps, perMove] at *; omega
theorem ask_at {Q' : Type} {R' : Q' → Type} [Data Q'] [∀ x, Data (R' x)] {ρ : ℕ} {more : Val → ℕ} (y : Q') :
    Ex lib 0 (wireAt ρ R' g more) (code y) (call (R := R') y) asCode .ask ((code y).size + toll g (code y).size + more (code y)) :=
  ⟨Sim.ask (J := wireAt ρ R' g more) (x := y) rfl fun r u hu => Sim.ret ⟨hu.1, by change (code y).size + (0 + (toll g (code y).size + more (code y))) ≤ _; omega⟩⟩
theorem draw_size (z : Draw F.G) : (code z).size ≤ 530 := by
  have := label_size z.e; have := op_size z.σ
  change Nat.size 3 + 1 + ((code z.e).size + (code z.σ).size + 1) + 1 ≤ _; rw [show Nat.size 3 = 2 by decide]; omega
theorem draw_plain (z : Draw F.G) : Ex lib 0 (wireAt (2 ^ 21) (Plain F.G) g (longer g)) (pair (num 1) (code z)) (drawPlain z) asCode .ask (1482 * g + 2000) :=
  (ask_at (R' := Plain F.G) (.inr (.draw z.e z.σ))).mono (fun _ _ => id) (by
    have := draw_size z
    change 2 + (code z).size + 1 + toll g (2 + (code z).size + 1) + longer g (pair (num 1) (code z)) ≤ _
    rw [toll_short (by omega), longer, if_pos ⟨rfl, rfl⟩]; omega)
theorem draw_signs (ζ) (z : Draw F.G) : Ex lib 0 (wireAt (2 ^ 21) (Signs F.G) g (signed g ζ)) (pair (num 1) (code z)) (drawSigns z) asCode (.comp .ask (.pair (.num 0) .id)) (1482 * g + 2000) :=
  ((ask_at (R' := Signs F.G) (.inl (.inr (.draw z.e z.σ)))).after (k := 3) rfl).mono (fun _ _ => id) (by
    have := draw_size z
    change 1 + (2 + (code z).size + 1) + 1 + toll g (1 + (2 + (code z).size + 1) + 1) + signed g ζ (pair (num 0) (pair (num 1) (code z))) + 3 + 1 ≤ _
    rw [toll_short (by omega), signed, if_neg (by simp [Val.fst]), longer, if_pos ⟨rfl, rfl⟩]; omega)
theorem same_more {β : Type} {p p' : Prog _ (Plain F.G) β} (h : Close (2 ^ 21) 0 p p') : Ladder.Same p p' :=
  same_of_close (O := { Z := More F.G, V := More.Ans, query_inj := Faithful.inj, answer_inj := fun _ => Faithful.inj, ρ := 2 ^ 21, g := 0, hash_fits := by decide, fits := fun z => plain_fits (.inr z) }) h
omit [Fine F] in
theorem euf_same {L : ℕ} {B B' : Instance → Prog (Bytes ⊕ Bytes) (Two (fun _ => Out) fun _ => Option Sig) (Bytes × Sig)} (h : ∀ pk, Ladder.Same (B pk) (B' pk)) :
    World.rom.euf65 false L B = World.rom.euf65 false L B' := Ladder.Same.pr (.right _ fun k => .left (Prog.Same.serve (h _) _ _) _) _
omit [Fine F] in
theorem marked {Q' : Type} {R' : Q' → Type} [Data Q'] [∀ x, Data (R' x)] [Data I'] [Data α'] [Nonempty α'] (E : Library) (M : Reduction) {j : ℕ} {m}
    (h : Cost.Plain m M.ans j) (hs : M.ans.simple) {below : Q' → Bool} (hm : ∀ y : Q', m (code y) → below y) :
    Law.Pointwise Full.Move.isHash (Sum.elim below fun _ => false) j (around (F := F) (k := k) R' E M I' α').host := fun x s hx => by
  refine ⟨(fun r => decode r.1) <$> link E M.ans (pair (code x) s), plain_map _ ?_, ?_⟩
  · rw [link_eq]
    refine plain_via (fun u hu => ?_) (Nilas.plain_marked (h.out _ _) (below_run _ _ hs _))
    rcases u with u | u
    · rw [down]; split_ifs with e
      exacts [⟨hm _ (e.choose_spec.symm ▸ hu), Nat.one_pos, fun _ => trivial⟩, trivial]
    · cases hu
  · exact (if_pos hx).trans (bind_bind (link _ M.ans (pair (code x) s)) (fun r => .ret (decode r.1)) fun a => .ret (a, s)).symm
omit [Fine F] in
theorem still_tables (t : Val) : (tables F.r.b).Writes keyBits t t (((F.N + 2) * F.Λ + 2 ^ 8) * 2 ^ 19) :=
  ⟨1, by omega, ⟨0, Nat.one_pos, Range.still _ _, trivial⟩, 1, by omega, ⟨0, Nat.one_pos, Range.still _ _, trivial⟩, trivial⟩
theorem reads_of {L : Library} {K M : Reduction} {x : Caps} {v t : Val} (e : M.ans = tableAns) (e' : K.ans = seedAns M.ans .ask) (l : Laid F.G t)
    (hs : ((atop (tables F.r.b)).fill (pair v t)).Holds (pair v t))
    (q : Seeded F k (Plain F.G) g L K (tables F.r.b) drawLent ((F.n + 1) * cellBits + (F.U * F.N * F.Λ + 1) * 2 ^ 18) x (pair v t)) : Reads F k (Plain F.G) g L K x (pair v t) := by
  refine ⟨q, fun a ℓ => ?_, kept_seeds (G := F.G) (c := .ask) (e ▸ e') l hs, fun a =>
    wired_base (x := known (num 1)) e' hs (wired_commit ⟨(small (F := F)).1, (small (F := F)).2.1⟩ e hs.2)⟩
  obtain ⟨_, _, _, _, _, _, _, rfl, u, _⟩ := l
  obtain ⟨p, z, h1, h2⟩ := wired_base (x := known (num 0)) (y := bits (ℓ + 1)) e' hs (wired_hash (a := a) (g := g) e u hs.2 ℓ)
  exact ⟨p, z, h1, fun d => (h2 d).trans (by beta_reduce; omega)⟩
theorem lattice_runs (hΛ : 2 ≤ F.Λ) (hL : LayerLaw) [Data α'] [Nonempty α'] [Faithful α'] {M N : Reduction} (e : M.ans = tableAns) {P : Base F.G Instance _ (Range.Plain F.G) α'} {n₀ f : ℕ} {out}
    {E : Fin F.G.f ↪ Party F.G} {S : Rep (Noted F.G (deals F k))} {x : Caps} {A : Full.Adversary F.G (deals F k)} (hA : Capped A x)
    (C : Cert (wire (Range.Plain F.G) g (long g)) M P Move.isHash (Range.Fit x.w) Shows (tables F.r.b) ⟨n₀, wide F, 2 ^ 17, ((F.N + 2) * F.Λ + 2 ^ 8) * 2 ^ 19⟩ (fun _ => f)
      (fun y => queryFee g (code y)) out fun _ => (F.n + 1) * cellBits + (F.U * F.N * F.Λ + 1) * 2 ^ 18) (B : Budget F g x.w 0 n₀ f out) (l : ∀ s t, P.S s t → Laid F.G t)
    (hS : ∀ s w, S s w → ∃ t rest, w = pair t rest ∧ seeds (.plain F.view) s.1.shown t) (D : Layered E S N) : let K := stacked N M isQuery .ask (seedAns M.ans .ask); let L := library g (longer g)
    Runs (Plain F.G) L K Instance α' A (steps F g x) (fun _ => true) 2 (Reads F k (Plain F.G) g L K x) ∧ ∀ i,
      Ladder.Same (aside Side.law (P.run (Full.toBase E A) i)) (aside More.law ((around (Plain F.G) L K Instance α').run A i)) := by
  intro K L
  have holds (s t) (h : P.S s t) : ((tables F.r.b).fill t).Holds t := let ⟨_, _, _, _, _, _, _, e, a, b⟩ := l s t h; e ▸ tables_hold a b
  have H := seeded_runs (E := E) (S := S) (N := N) (ok := Reads F k (Plain F.G) g L K x) hΛ hA (C.via (ι := more) sim_more) B draw_plain still_tables le_rfl hS D (fun _ => ask_lays) holds
    fun s v t h hs q => reads_of e rfl (l s t h) hs q
  have : Cost.Plain anyCall M.ans 2 := e ▸ plain_table
  exact ⟨⟨costs_mono H.1 (by omega), marked _ _ (m := anyCall) (plain_seeds (by decide)) (by change (seedAns M.ans .ask).simple; rw [e]; decide) fun _ _ => rfl⟩,
    fun i => (plain_law hL A i P).trans (Prog.Same.map (Prog.Same.serve (same_more (H.2 i (size_instance i))) _ _) _)⟩
theorem unforgeable_of (hM : ∀ F [Fine F], MsisCert F) (hE : ∀ F [Fine F], EufCert F) (hK : ∀ F [Fine F], LatticeCert F) (hC : ∀ F [Fine F], LayerCode F) (hL : LayerLaw) :
    Unforgeable := fun F k ok hΛ hk few => by
  have : Fine F := ⟨ok⟩
  obtain ⟨E, hG⟩ := fit_of ok few
  obtain ⟨S, N, sN, hS, D⟩ := hC F F.view E (.plain _) k hk
  obtain ⟨M, sM, aM, cM⟩ := hM F
  choose U sU aU cU using hE F
  choose K sK hK' aK cK using fun τ => (hK F E τ).1
  choose T sT hT' aT cT using fun τ => (hK F E τ).2
  let tg : Code := .comp .ask (.pair (.num 0) .id)
  have size (M : Reduction) (c : Code) (h : c.size ≤ 10) (h' : M.ans.size ≤ 300) : (stacked N M isQuery c (seedAns M.ans c)).size ≤ 2 ^ 19 + M.size + 2 * M.host.size + 2000 := by
    simp only [stacked, midCode, seedAns, seedAnsBy, seedRead, Reduction.size, Code.size, Nat.size_zero, Nat.size_one, show Nat.size 2 = 2 by decide, show Nat.size 3 = 2 by decide] at *; omega
  refine ⟨⟨fun i => stacked N (U i) isQuery tg (seedAns (U i).ans tg), stacked N M isQuery .ask (seedAns M.ans .ask), fun τ => stacked N (K τ) isQuery .ask (seedAns (K τ).ans .ask),
    fun τ => stacked N (T τ) isQuery .ask (seedAns (T τ).ans .ask)⟩, fun i => ?_, ?_, fun τ => ⟨?_, ?_⟩, fun g x A hA => ?_⟩
  · have := size (U i) tg (by decide) (aU i ▸ by decide); have := sU i; simp only [Reduction.size] at *; omega
  · have := size M .ask (by decide) (aM ▸ by decide); simp only [Reduction.size] at *; omega
  · have := size (K τ) .ask (by decide) (aK τ ▸ Sized.out); have := sK τ; have := hK' τ; dsimp only; omega
  · have := size (T τ) .ask (by decide) (aT τ ▸ Sized.out); have := sT τ; have := hT' τ; dsimp only; omega
  have big : 2 ^ 21 ≤ wide F := by have := Nat.mul_le_mul (show 2 ≤ F.N + 1 by have := ok.2.1; omega) (show 4 ≤ F.Λ + 2 by omega); change _ ≤ (F.N + 1) * (F.Λ + 2) * 2 ^ 18; omega
  obtain ⟨P, _, _, _, c₁, b₁, l₁⟩ := cM g x.w
  have m := seeded_runs (E := E) (S := S) (N := N) (ok := fun s => Seeded F k (Plain F.G) g (library g (longer g)) (stacked N M isQuery .ask (seedAns M.ans .ask)) (known (num 0)) drawLent 0 x s ∧
    Passes g (library g (longer g)) (stacked N M isQuery .ask (seedAns M.ans .ask)) id s) hΛ hA (c₁.via (ι := more) sim_more) b₁ draw_plain (fun _ => trivial) (Nat.zero_le _) hS D (fun _ => ask_lays)
    (fun _ _ _ => rfl) fun s v t _ hs q => ⟨q, passes_of (N := M) rfl hs (passes_plain aM t)⟩
  choose Pu c₂ l₂ using fun i => cU i g x.w
  have u (i) (ζ) (hζ : Monotone ζ) := let ⟨_, _, _, c, b⟩ := c₂ i ζ hζ (2 ^ 21) (by decide) big
    seeded_runs (E := E) (S := S) (N := N) (ok := fun s => Seeded F k (Signs F.G) g (library g (signed g ζ)) (stacked N (U i) isQuery tg (seedAns (U i).ans tg)) (known (num 0)) (tagged drawLent) 0 x s ∧
      Passes g (library g (signed g ζ)) (stacked N (U i) isQuery tg (seedAns (U i).ans tg)) (Shape.node (known (num 0))) s) hΛ hA (c.via (ι := moreSigns) sim_moreSigns) b (draw_signs ζ) (fun _ => trivial)
      (Nat.zero_le _) hS D (fun _ => tag_lays) (fun _ _ _ => rfl) fun s v t _ hs q => ⟨q, passes_of (N := U i) rfl hs (passes_euf (aU i) t)⟩
  choose Pk _ _ _ c₃ b₃ d₃ l₃ using fun τ => cK τ g x.w
  choose Pt _ _ _ c₄ b₄ d₄ l₄ using fun τ => cT τ g x.w
  have key (τ) := lattice_runs (E := E) (N := N) hΛ hL (aK τ) hA (c₃ τ) (b₃ τ) (d₃ τ) hS D
  have sis (τ) := lattice_runs (E := E) (N := N) hΛ hL (aT τ) hA (c₄ τ) (b₄ τ) (d₄ τ) hS D
  refine ⟨⟨fun i ζ hζ => ⟨(u i ζ hζ).1, ?_⟩, ⟨costs_mono m.1 (by omega), ?_⟩, fun τ => ⟨(key τ).1, (sis τ).1⟩⟩, fun v hv => ?_⟩
  · have : Cost.Plain leftCall (U i).ans 1 := aU i ▸ Plain.mono (show Cost.Plain leftCall eufAns _ by unfold eufAns route; infer_instance) (by decide)
    have : Cost.Plain leftCall (.comp tg (.pair (.num 1) (.pair (.num 3) .fst))) 1 := Plain.mono (by unfold tg; infer_instance) (by decide)
    refine marked _ _ (m := leftCall) (plain_seeds le_rfl) (by change (seedAns (U i).ans tg).simple; rw [aU i]; decide) fun y h => ?_
    cases y; exacts [rfl, absurd (of_decide_eq_true h) (by simp [code, Val.fst])]
  · have : Cost.Plain anyCall M.ans 1 := aM ▸ Plain.mono (show Cost.Plain anyCall plainAns _ by unfold plainAns route; infer_instance) (by decide)
    exact marked _ _ (m := anyCall) (plain_seeds le_rfl) (by change (seedAns M.ans .ask).simple; rw [aM]; decide) fun _ _ => rfl
  intro c
  have side := Common.Ladder.sideOracles _ _ (Side.law (G := F.G)); have most := Common.Ladder.sideOracles _ _ (More.law (G := F.G))
  have hB := Full.toBase_asks E hA.1; have hv' := Full.toBase_bounds (E := E) hA.1 hv
  have fit : (one F).Fit F.r.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) := (ShortLived.rowsFit F.r ok.1 F.n).1
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, hb, few⟩ := Short.row_sizes ok.1 ok.2.2.2.2.1
  have rg : Short.Ranges F.r.widths (one F).B (one F).cap := ⟨⟨fit.widths.2.1, z1, fit.widths.2.2.1, z2⟩, ⟨z3, z4, z5, z6⟩, ⟨z7, z8⟩, fit.widths.2.2.2.2.2, hb, few⟩
  have lifts (y) : F.G.lift v c y = F.G.lift (v.under (max · 1) 0) c y := by
    simp only [Setting.lift, Rules.under, Gains.under, mul_zero, add_zero, max_self, show max 2 1 = 2 from rfl]
  refine Full.le_lift hG (Sampler.fits F.G F.r ⟨ok.1, rfl, rfl, rfl, rfl, rfl, ok.2.2.2.2.1⟩ k) hA.1 hv ((outer_holds F.G E _ hG _ x.m hB.2).trans (add_le_add (add_le_add
    (sum_le_sum fun i _ => ?_) ?_) ((lifts _).symm ▸ lift_mono F.G _ _ ENNReal.toReal_nonneg (sum_le_sum fun τ _ => ?_)
      (core_near reshares seals reads guards guesses counts F.G E _ hG _ x.qS x.m _ hB hv'))))
  · refine ((l₂ i _).trans ((euf_sorted ..).trans ((euf_same fun pk => signs_law (S := S) hL A pk (Pu i)).trans (euf_sorted ..).symm))).trans_le ?_
    exact Nilas.euf_close ((World.romWith (More.law (G := F.G))).mldsa false Stock.key F.L 55) _ (d := inferInstanceAs (Data ((Bytes ⊕ More F.G) ⊕ Bytes)))
      (d' := (inferInstance : ∀ y, Data (Signs F.G y))) (ρ := 2 ^ 21) plain_fits (fun sk m => leaves_wider (fun _ u => le_trans u (by decide)) (Gyre.sign_short _ F.L sk.1 sk.2 m))
      fun pk => (u i 0 fun _ _ _ => le_rfl).2 pk (size_instance pk)
  · split_ifs
    · rfl
    · exact (l₁ _).trans_eq ((side.2.2.1 _ _ _).trans ((msis_same (W := .rom) fun a => (plain_law (S := S) hL A a P).trans
        (Prog.Same.map (Prog.Same.serve (same_more (m.2 a (size_seed a))) _ _) _)).trans (most.2.2.1 _ _ _).symm))
  · have rules := (reduces_of outer_holds reshares seals reads guards guesses counts F.G E _ hG _ x.qS x.m _ hB hv').2 τ
    have b := Short.bound Short.hintsNear Short.keyNear fit rg _ x.m _ rules.2 rules.1 (Nilas.factor_le (small (F := F)).2.2.2.2.1)
    have e₁ := (l₃ τ (Full.toBase E A)).trans ((side.2.1 _ _).trans ((mlwe_same (W := .rom) fun a t => (key τ).2 (a, t)).trans (most.2.1 _ _).symm))
    have e₂ := (l₄ τ (Full.toBase E A)).trans ((side.2.2.2.1 _ _ _).trans ((stmsis_same (W := .rom) fun a t => (sis τ).2 (a, t)).trans (most.2.2.2.1 _ _ _).symm))
    refine b.trans (le_of_eq (congrArg₂ (· + 1.004 * ·) ?_ (congrArg (· + 1 / 2 ^ 199) (congrArg₂ (· + ·) e₁ e₂))))
    simp only [Rules.under, Gains.under, mul_zero, add_zero, show max (max 1 2) 1 = max 1 2 from rfl]; rfl
omit [Fine F] in
theorem unforgeable : Unforgeable := unforgeable_of (fun F _ => msisCert (hosted F)) (fun F _ => eufCert (hosted F)) (fun F _ => latticeCert (hosted F) (simCode (F := F)) heldLaw)
  (fun F _ => layerCode F (backCode F)) layerLaw
omit [Fine F] in
theorem scores_size (ok : F.Ok) (hk : k ≤ 16) (κ i φ) : (code (.scores κ i φ : Full.Move F.G (deals F k))).size ≤ 2 ^ 33 := by
  have : Fine F := ⟨ok⟩
  obtain ⟨-, -, -, hU, -, hΛ, -⟩ := ok
  have one (y : Fin k → Fq) : (code y).size ≤ 401 := (Nilas.size_fn (b := 24) fun _ => (Small.out _).trans (by decide +kernel)).trans (by omega)
  have m := Nilas.size_fn (f := matrix φ) (b := 528300) fun b => by
    have a := Nilas.size_fn (f := (matrix φ b).1) fun _ => one _; have a' := Nilas.size_fn (f := (matrix φ b).2.1) fun _ => one _
    have a'' := Nilas.size_fn (f := (matrix φ b).2.2) fun _ => one _
    change (code (matrix φ b).1).size + ((code (matrix φ b).2.1).size + (code (matrix φ b).2.2).size + 1) + 1 ≤ _; omega
  have a : (code κ).size ≤ 65 := Nilas.size_nat (κ.isLt.trans hU); have := size_party i
  change Nat.size 4 + 1 + ((code κ).size + ((code i).size + (code (matrix φ)).size + 1) + 1) + 1 ≤ _
  rw [show Nat.size 4 = 3 by decide]; change _ ≤ F.Λ * _ + 1 at m; omega
omit [Fine F] in
theorem steps_claim : Steps := fun F ok hL => by
  have size := fun k hk => scores_size (k := k) ok hk
  obtain ⟨hr, _, hN, hU, hn, hΛ, _⟩ := ok
  have c := (Short.rows_small _ hr).2.2.2.1
  have a (k : ℕ) {Λ : ℕ} (e : F.Λ ≤ Λ) : (F.N + k) * F.Λ ≤ (128 + k) * Λ := Nat.mul_le_mul (by omega) e
  refine ⟨fun g h => ?_, ?_, fun e => ?_, size⟩
  · have l := Nat.mul_le_mul hL (show 2 ^ 31 + 2 ^ 6 * toll g (2 ^ 13) ≤ 2 ^ 31 + 2 ^ 6 * (2 ^ 20 * 9) by unfold toll; omega)
    have b {Λ : ℕ} (e : F.Λ ≤ Λ) := Nat.mul_le_mul (Nat.add_le_add_right (a 2 e) (2 ^ 8)) (Nat.mul_le_mul_left (2 ^ 10) h)
    refine ⟨?_, ?_, fun e => ⟨?_, ?_⟩⟩
    iterate 2 have := a 8 hΛ; have := a 0 hΛ; have := b hΛ; simp only [steps, Range.steps, toll, Nat.add_zero] at *; omega
    iterate 2 have := a 8 e; have := a 0 e; have := b e; simp only [steps, Range.steps, toll, Nat.add_zero] at *; omega
  · have := a 8 hΛ; have := a 0 hΛ; have := a 2 hΛ; simp only [steps, Range.steps, toll, Nat.add_zero] at *; omega
  · have := Nat.mul_le_mul (Nat.mul_le_mul e hN) hΛ; simp only [cellBits]; omega
omit [Fine F] in
set_option maxHeartbeats 800000 in
theorem factor_claim : Factor := by
  refine ⟨fun m n => ?_, fun m hm n hn o ho => by
    have : (640 * m + 1087) / 1088 ≤ 753 ∧ (512 * n + 1087) / 1088 ≤ 723 ∧ (25 * o + 1087) / 1088 ≤ 1 := ⟨by omega, by omega, by omega⟩
    simp only [drawUnits, streams, blocks, blocks']; split_ifs <;> omega, fun ⟨m, n, o⟩ => ?_, fun r hr m m' => ?_, fun n r h => by simp only [lookUnits, perms]; omega, fun p h => by omega⟩
  · simp only [drawUnits, streams, blocks, blocks', if_true]
    obtain ⟨c, d, e, e₁, e₂, e₃, h₁, h₂, h₃⟩ : ∃ c d e, (128 * (m + n) + 960) / 1088 = c ∧ (640 * m + 1087) / 1088 = d ∧ (512 * n + 1087) / 1088 = e ∧
        128 * (m + n) ≤ 1088 * c + 127 ∧ 1088 * d ≤ 640 * m + 1087 ∧ 1088 * e ≤ 512 * n + 1087 := ⟨_, _, _, rfl, rfl, rfl, by omega, by omega, by omega⟩
    rw [e₁, e₂, e₃]; clear e₁ e₂ e₃
    rcases (by omega : c ≤ 1 ∨ 2 ≤ c) with _ | _
    · have : m ≤ 9 := by omega
      interval_cases m <;> omega
    · omega
  · simp only [drawUnits, streams, blocks, blocks']
    obtain ⟨c, d, e, f, e₁, e₂, e₃, e₄, h₁, h₂, h₃, h₄⟩ : ∃ c d e f, (640 * m + 512 * n + 23 * o + 1087) / 1088 = c ∧ (640 * m + 1087) / 1088 = d ∧ (512 * n + 1087) / 1088 = e ∧
        (25 * o + 1087) / 1088 = f ∧ 640 * m + 512 * n + 23 * o ≤ 1088 * c ∧ 1088 * d ≤ 640 * m + 1087 ∧ 1088 * e ≤ 512 * n + 1087 ∧ 1088 * f ≤ 25 * o + 1087 :=
      ⟨_, _, _, _, rfl, rfl, rfl, rfl, by omega, by omega, by omega, by omega⟩
    rw [e₁, e₂, e₃, e₄]; clear e₁ e₂ e₃ e₄
    intro h
    have : f ≤ 1 := by omega
    rcases (by omega : c ≤ 2 ∨ 3 ≤ c) with _ | _
    · have : m ≤ 3 := by omega
      have : n ≤ 4 := by omega
      interval_cases m <;> interval_cases n <;> interval_cases c <;> interval_cases f <;> first | omega | (split_ifs <;> exact ⟨by omega, by omega⟩)
    · split_ifs <;> exact ⟨by omega, by omega⟩
  · have : r.b ∈ [9, 10, 11, 12, 13] := (by decide +kernel : ∀ r ∈ rows, r.b ∈ [9, 10, 11, 12, 13]) r hr
    simp only [commitUnits, blocks, blocks']
    generalize r.b = b at *
    obtain ⟨c, d, e, e₁, e₂, e₃, h₁, h₂, h₃⟩ : ∃ c d e, (512 + 24 * m + b * m' + 1087) / 1088 = c ∧ (25 * m + 1087) / 1088 = d ∧ (b * m' + 1087) / 1088 = e ∧
        512 + 24 * m + b * m' ≤ 1088 * c ∧ 1088 * d ≤ 25 * m + 1087 ∧ 1088 * e ≤ b * m' + 1087 := ⟨_, _, _, rfl, rfl, rfl, by omega, by omega, by omega⟩
    rw [e₁, e₂, e₃]; clear e₁ e₂ e₃
    have one : c = 1 ∧ d ≤ 1 ∧ e ≤ 1 ∨ 2 ≤ c := by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl <;> rcases one with ⟨rfl, _, _⟩ | _ <;> split_ifs <;> omega
omit [Fine F] in
theorem shapes_claim : Shapes := fun F k ok E => by
  have : Fine F := ⟨ok⟩
  obtain ⟨s₁, s₂, -, s₄⟩ := Range.shapes_claim F ok E
  have draw (t u) (e : drawLent.out none t = some u) (x : Bytes ⊕ More F.G) (hx : t.Holds (code x)) (r : Plain F.G x) : u.Holds (code r) := by
    have l := Shape.sides (p := (code x).fst) (q := (code x).snd) (by cases x <;> exact hx)
    simp only [drawLent] at e
    split at e <;> cases e
    rename_i e₁ e₂
    rw [e₁] at l
    obtain y | z := x
    · exact absurd (num.inj l.1) (by decide)
    · have := (Shape.sides (p := (code z).fst) (q := (code z).snd) (by rcases z with (_ | _ | _) | _ <;> exact l.2)).1
      rw [e₂] at this
      rcases z with (_ | _ | _) | _ <;> first | exact drawn_holds r | exact absurd (num.inj this) (by simp)
  refine ⟨⟨fun t u e x hx r _ => draw t u e x hx r, fun j t u e => by cases e⟩, ⟨fun t u e x hx r _ => ?_, fun j t u e => ?_⟩,
    ⟨fun t u e x hx r _ => ?_, fun j t u e => by cases e⟩, ⟨fun t u e x hx r _ => ?_, fun j t u e => by cases e⟩, fun e σ => s₄ e σ, fun t y h => ⟨rfl, h⟩⟩
  · have l := Shape.sides (p := (code x).fst) (q := (code x).snd) (by cases x <;> exact hx)
    simp only [tagged] at e
    split_ifs at e with h
    rw [h] at l
    obtain y | m := x
    exacts [draw _ u e y l.2 r, absurd (num.inj l.1) (by simp)]
  · simp only [tagged] at e; split_ifs at e; cases e
  · rcases x with y | z | ⟨a, σ⟩
    exacts [s₁.1 t u e (.inl y) hx r (side_fits (F := F) (.inl y) r), s₁.1 t u e (.inr z) hx r (side_fits (.inr z) r), by
      have l := Shape.sides (p := num 1) (q := code (3, a, σ)) hx
      have l' := (Shape.sides (p := num 3) (q := code (a, σ)) l.2).1
      simp only [sideLent] at e
      split at e <;> cases e <;> rename_i h <;> rw [h] at l' <;> exact absurd (num.inj l') (by simp)]
  · rcases x with y | z | ⟨a, σ⟩
    exacts [s₂.1 t u e (.inl y) hx r (side_fits (F := F) (.inl y) r), s₂.1 t u e (.inr z) hx r (side_fits (.inr z) r), by
      have l := (Shape.sides (p := num 1) (q := code (3, a, σ)) hx).1
      simp only [hashLent] at e
      split at e <;> cases e
      rename_i h; rw [h] at l; exact absurd (num.inj l) (by simp)]
omit [Fine F] in
theorem matrix_inj {G : Setting} {X : Full.Dealing G} : Injective (matrix (G := G) (X := X)) := fun φ ψ e => by
  refine LinearMap.pi_ext fun b y => ?_
  have h := congrFun e b
  simp only [matrix, Prod.mk.injEq] at h
  have part {n : ℕ} (ι : (Fin n → Fq) →ₗ[Fq] (Fin 17 → Fq) × Dealt) (u : ∀ i, φ (Pi.single b (ι (Pi.single i 1))) = ψ (Pi.single b (ι (Pi.single i 1)))) (v) :
      φ (Pi.single b (ι v)) = ψ (Pi.single b (ι v)) :=
    LinearMap.congr_fun (f := φ ∘ₗ LinearMap.single Fq _ b ∘ₗ ι) (g := ψ ∘ₗ LinearMap.single Fq _ b ∘ₗ ι) (LinearMap.pi_ext' fun i => LinearMap.ext_ring (u i)) v
  have a₁ := part (LinearMap.inl ..) (congrFun h.1) y.1
  have a₂ := part (LinearMap.inr .. ∘ₗ LinearMap.inl ..) (congrFun h.2.1) y.2.1
  have a₃ := part (LinearMap.inr .. ∘ₗ LinearMap.inr ..) (congrFun h.2.2) y.2.2
  have s : y = (y.1, 0) + (0, y.2.1, 0) + (0, 0, y.2.2) := by ext <;> simp
  rw [s, Pi.single_add, Pi.single_add, map_add, map_add, map_add, map_add]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) a₁ a₂) a₃
omit [Fine F] in
theorem move_inj {G : Setting} {X : Full.Dealing G} : Set.InjOn (code (α := Full.Move G X)) {y | Neat y} := fun x hx y hy e => by
  have t (x : Full.Move G X) : (code x).fst = num x.ctorIdx := by cases x <;> rfl
  have h := num.inj ((t x).symm.trans (e ▸ t y))
  cases x <;> cases y <;> first | (simp [Full.Move.ctorIdx] at h; done) | skip
  · exact congrArg _ (Range.move_inj hx hy (pair.inj e).2)
  · have := code_inj (α := Label G × (Fin 17 → Fq)) (pair.inj e).2; simp only [Prod.mk.injEq] at this; simp [this]
  · have := code_inj (α := Fin G.U × Party G) (pair.inj e).2; simp only [Prod.mk.injEq] at this; simp [this]
  · obtain ⟨e₁, e⟩ := pair.inj (pair.inj (pair.inj e).2).2
    obtain rfl := code_inj (α := Fin G.U) e₁; obtain rfl := code_inj (α := Party G) (pair.inj e).1; rfl
  · obtain ⟨e₁, e⟩ := pair.inj (pair.inj e).2; obtain ⟨e₂, e₃⟩ := pair.inj e
    obtain rfl := code_inj (α := Fin G.U) e₁; obtain rfl := code_inj (α := Party G) e₂
    exact congrArg _ (matrix_inj (code_inj (α := Lot G → (Fin 17 → Full.Mask X) × (Fin 17 → Full.Mask X) × (Fin (5 * 256) → Full.Mask X)) e₃))
omit [Fine F] in
theorem codes_claim : Codes := fun F k ok => by
  have : Fine F := ⟨ok⟩
  refine ⟨move_inj, fun _ => Faithful.inj, Faithful.inj, ?_, plain_fits⟩
  rintro ((x | x) | x) <;> exact fun _ _ e => code_inj e
omit [Fine F] in
theorem forgers_claim : Forgers := fun G L B => (euf_sorted L B).trans (congrArg _ (funext fun pk => congrArg (fun f => aside More.law ((B pk).via f)) (funext fun | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl)))
omit [Fine F] in
open Superposed in
theorem lifts_at {I Q α Q' I' α' : Type} {R : Q → Type} {R' : Q' → Type} [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [Data α] [Data Q'] [∀ x, Data (R' x)]
    [Data I'] [Data α'] [Nonempty α'] {M : Reduction} {A : Quantum.Attacker I Q R α} {c : Q → Bool} {more o m ok} {g T j q d h ρ b : ℕ} {i : I'} (hg : 0 < g) (hi : (code i).size ≤ 2 ^ 18)
    (hA : A.Caps c j q d h) (hM : M.Costs I' α' R' (library g more) c ρ b A.shadow (2 ^ 18) T ok)
    (hP : Law.Pointwise c (Sum.elim o fun _ => false) m (M.layer (library g more) c : Layer I R α I' R' α').host) :
    Lifted α' R' (library g more) M c A i o m j q d ∧ Lives α' R' (library g more) ρ (fun _ => true) M c A i ok (T / g + m * h) ∧
    Unrolls α' R' (library g more) ρ (Sum.elim o fun _ => false) M c A i (2 * (j * m) * q) (2 * (j * m) * d) (T / g + m * h) := by
  let E := library g more
  have wide : Law.Pointwise c (Sum.elim o fun _ => true) m (M.layer E c : Layer I R α I' R' α').host := fun y s hy =>
    let ⟨f, p, e⟩ := hP y s hy; ⟨f, plain_wider (by rintro (z | z) u; exacts [u, rfl]) p, e⟩
  have fee (z : Q' ⊕ ℕ × Val) : g ≤ E.toll (z.map code id) := by
    have t (n : ℕ) : g ≤ toll g n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    cases z; exacts [(t _).trans (Nat.le_add_right _ _), t _]
  have along {β : Type} : ∀ {p : Cost.Low R' β} {k m}, Law.Plain (Sum.elim o fun _ => false) p k →
      Along E ρ (fun z => !Sum.elim o (fun _ => false) z) p m fun _ j => j = m := fun {p} => by
    induction p with
    | ret => exact fun _ => rfl
    | draw => exact fun u => u.elim
    | ask z f ih => exact fun u r _ => by beta_reduce; rw [u.1]; exact ih r (u.2.2 r)
  have within (s : Val) : Within R R' E ρ (Sum.elim o fun _ => false) M c s := fun y hy => by
    obtain ⟨f, p, e⟩ := hP y s hy
    have e' : (·, s) <$> (keeps R R' E M).ans s y = (·, s) <$> f :=
      Eq.trans (bind_bind (link E M.ans (.pair (code y) s)) (fun r => .ret (decode r.1)) fun a => .ret (a, s)) ((if_pos hy).symm.trans e)
    exact along (k := m) (plain_unmap (f := (·, s)) (e' ▸ plain_map _ p))
  exact ⟨Superposed.lifted hA wide, lives hA wide hM hi hg fun z _ => fee z, usual _ _ _ I' Q' α' R R' _ M _ _ m i A j q d h _ _ _ hA (Superposed.lifted hA wide)
    ((lives (c := Sum.elim o fun _ => false) hA wide hM hi hg fun z _ => fee z).imp fun s _ => within s)⟩
omit [Fine F] in
theorem lifts_claim : Lifts := fun F k Q' I' α' R' _ _ _ _ _ M A more o m ok g T j q d h i hg hi hA hM => lifts_at hg hi hA hM.1 hM.2
end Cost.Range.Seeds
