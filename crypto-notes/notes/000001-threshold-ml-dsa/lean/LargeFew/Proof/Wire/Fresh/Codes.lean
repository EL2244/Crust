import LargeFew.Proof.Wire.Fresh.Bits

/-! # Boards on the small cells, from their code for rows, sums and responses -/
noncomputable section
namespace LargeFew.Wire.Fresh
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (g : Outer R) (C C' : Finset p.Helper) (Cs : Finset p.Signer)

/-! ## Values of cells that are not hidden -/
def kv (v : View p) (l : p.Signer) : Parts R R.P := only v (0, 0, Pi.single l (R.wide.top (g (.xi v l))), fun i => Pi.single l fun c => g (.sigma v i l c))
def chainOf (v : View p) (i : ℕ) (j : p.Signer) : Chain R := ((List.range i).map fun n => (g (.xi (home v n) j), g (.sigma (home v n) n j false)), g (.xi v j))
def bd (v : View p) (j : p.Signer) : Message R :=
  let b (i : Fin 16) : (p.Signer → Bool → R.K) × Tag := if Answers v i then
    g (.hash (.body v i j (chainOf g v i j))) + (0, g (.hash (.tell v i j (g (.sigma v i j true))))) else 0
  (only v (0, 0, 0, fun i => (b i).1), fun i => (b i).2)
def lockOf (v : View p) (i : ℕ) (j : p.Signer) : Vec 5 Fq := g (.hash (.lock v i j (g (.sigma v i j true))))

/-! ## Boards -/
variable (R) in
abbrev Vals := (Listing p → Fin 16 → R.P) × (Listing p → Fin 16 → R.P × R.K)
variable (R) in
structure Code where
  hand : p.Helper → p.Req → Job R → OnBits R (Rows R)
  close : Vals R → Job R → p.Signer → View p → OnBits R (Msg R × Vals R)
  resp : Job R → p.Signer → View p → ℕ → OnBits R (Vec 5 Fq)
def Code.via (c : Code R) (h : (z : Bit p) → OnBits R (Val (Of R) z)) : Code R :=
  ⟨fun a x J => (c.hand a x J).via h, fun m J j v => (c.close m J j v).via h, fun J j v i => (c.resp J j v i).via h⟩
variable (R) in
abbrev St := Sums R × (p.Req → Option (Job R))
/-- The terms d_a of a hand-off. -/
def draws (t : p.Req → Name → p.Helper → Vec 6 Fq) (done : Set p.Helper) (Ω : Name → Vec 6 Fq) (a : p.Helper) (x : p.Req) : PMF (Fin p.most → Slot R → Vec 6 Fq) :=
  eachAttempt x fun n => let O := (makers C x n).erase a
    if a ∉ makers C x n then pure 0 else if ∀ l ∈ O, l ∈ done then pure (Ω n - ∑ l ∈ O, t x n l) else unif (Vec 6 Fq)
def noted (M : Sums R) (a : p.Helper) (x : p.Req) (d : Fin p.most → Slot R → Vec 6 Fq) : Sums R :=
  { M with terms := update M.terms x fun n => update (M.terms x n) a (∑ g, ∑ s with n = nameOf x.attempts g.val s.val, d g s) }
def closed (c : Code R) (M : Sums R) (j : p.Signer) (v : View p) (J : Option (Job R)) : OnBits R (Msg R × Sums R) :=
  J.elim ((·, M) <$> sample (unif (Msg R))) fun J => (fun r => (r.1 - ∑ l ∈ (hon Cs v).erase j, M.sent v l, { M with masked := r.2.1, opened := r.2.2 })) <$>
    c.close (M.masked, M.opened) J j v
def board (c : Code R) : (x : Sum.Post R) → St R → OnBits R (x.Reply × St R)
  | .other z, s => pure (g z, s)
  | .hash z, s => pure (g (.hash z), s)
  | .hand a x J Ω done, s => do
    let r ← c.hand a x J
    (fun d => ((r, d), noted s.1 a x d, update s.2 x ((s.2 x).or (some J)))) <$> sample (draws C s.1.terms done Ω a x)
  | .step j v _ d, s => (fun r => ((only v r.1, 0) + bd g v j, { r.2 with sent := update r.2.sent v (update (r.2.sent v) j r.1) }, s.2)) <$>
      closed Cs c s.1 j v ((s.2 v.list.coin.1).filter fun _ => d.isSome)
  | .respond j v i, s => (·, s) <$> (s.2 v.list.coin.1).elim (pure 0) fun J => c.resp J j v i
  | .show j v i k _, s => pure (k = g (.sigma v i j true), s)
theorem board_via (c : Code R) (h) (x : Sum.Post R) (s : St R) : (board g C Cs c x s).via h = board g C Cs (c.via h) x s := by
  cases x with
  | hand => simp only [board, via_bind, via_map, via_sample]; rfl
  | step j v y d => simp only [board, closed, via_map]; cases Option.filter _ (s.2 v.list.coin.1) <;> simp only [Option.elim, via_map, via_sample]; rfl
  | respond j v i => simp only [board, via_map]; cases s.2 v.list.coin.1 <;> rfl
  | _ => rfl
abbrev run (c : Code R) (D : Prog (Sum.Post R) Sum.Post.Reply Prop) : ℝ≥0∞ := score (fair R) (board g C Cs c) ({}, fun _ => none) D
abbrev lawOf {α : Type} (q : OnBits R α) (T : Bits R) : PMF (α × Bits R) := lawWith (ro (fair R)) q T

variable {C Cs} {k : ℕ}
/-- Two codes whose parts give equal values along the rules. -/
theorem boards_le {c c' : Code R} (E : Sum.Rec R → Vals R → Vals R → Bits R → Bits R → Prop)
    (hand : ∀ B a x J Ω done m m' T T' y, Good C Cs B → B.Allows C Cs k (.hand a x J Ω done) → E B m m' T T' →
      Coupled (fun r r' => r.1 = r'.1 ∧ E (B.after (.hand a x J Ω done) y) m m' r.2 r'.2) 1 0 (lawOf (c.hand a x J) T) (lawOf (c'.hand a x J) T'))
    (quiet : ∀ B j v y m m' T T' r, Good C Cs B → B.Allows C Cs k (.step j v y none) → E B m m' T T' → E (B.after (.step j v y none) r) m m' T T')
    (close : ∀ B j v y d J m m' T T' z, Good C Cs B → B.Allows C Cs k (.step j v y (some d)) → B.jobs v.list.coin.1 = some J → E B m m' T T' →
      Coupled (fun r r' => only v r.1.1 = only v r'.1.1 ∧ E (B.after (.step j v y (some d)) z) r.1.2 r'.1.2 r.2 r'.2) 1 0
        (lawOf (c.close m J j v) T) (lawOf (c'.close m' J j v) T'))
    (resp : ∀ B j v i J m m' T T', Good C Cs B → B.Allows C Cs k (.respond j v i) → B.jobs v.list.coin.1 = some J → E B m m' T T' →
      Coupled (fun r r' => r.1 = r'.1 ∧ E B m m' r.2 r'.2) 1 0 (lawOf (c.resp J j v i) T) (lawOf (c'.resp J j v i) T'))
    (init : E {} 0 0 (fun _ => none) fun _ => none) {D} (fr : Sum.Always C Cs k D {}) : run g C Cs c D ≤ run g C Cs c' D := by
  refine sim (fun B (s t : St R × Bits R) => Good C Cs B ∧ s.1.2 = B.jobs ∧ t.1.2 = B.jobs ∧ s.1.1.terms = t.1.1.terms ∧
    (∀ v, ¬ Done Cs B v → s.1.1.sent v = t.1.1.sent v) ∧ E B (s.1.1.masked, s.1.1.opened) (t.1.1.masked, t.1.1.opened) s.2 t.2) ?_ fr
    ⟨good_init, rfl, rfl, rfl, fun _ _ => rfl, init⟩
  rintro B x ⟨⟨M, js⟩, T⟩ ⟨⟨M', js'⟩, T'⟩ a ⟨gd, rfl, rfl, e₁, e₂, e⟩
  dsimp only at e₁ e₂ e
  have ga := good_after gd a
  cases x with
  | hand a' x J Ω done =>
    simp only [under, board, lawWith_seq, _root_.Common.lawWith_map, lawWith_sample, PMF.map_bind, PMF.map_comp, e₁]
    refine cbind (hand B a' x J Ω done _ _ T T' 0 gd a e) ?_
    rintro ⟨r, U⟩ ⟨r', U'⟩ ⟨rfl, q⟩
    exact of_maps _ fun d => ⟨rfl, ga 0, rfl, rfl, by simp only [comp, noted, e₁], e₂, q⟩
  | step j v y d =>
    have dn {v'} (r) := done_step (v' := v') (r := r) a
    obtain ⟨J, hJ, -⟩ := a.2.2.2.2.2.2.1
    have hJ : B.jobs v.list.coin.1 = some J := hJ
    have up {m m' : Msg R} {u r} (h : ¬ Done Cs (B.after (.step j v y d) r) u) (q : u = v → m = m') :
        update M.sent v (update (M.sent v) j m) u = update M'.sent v (update (M'.sent v) j m') u := by
      by_cases c : u = v
      · subst c; rw [update_self, update_self, e₂ u (not_done a), q rfl]
      · rw [update_of_ne c, update_of_ne c, e₂ u fun n => h ((dn r).2 (.inl n))]
    cases d with
    | none =>
      simp only [under, board, closed, hJ, Option.isSome_none, Option.filter_some, Bool.false_eq_true, if_false, Option.elim, _root_.Common.lawWith_map,
        lawWith_sample, PMF.map_comp]
      exact of_maps _ fun u => ⟨rfl, ga 0, rfl, rfl, e₁, fun u' h => up h fun _ => rfl, quiet B j v y _ _ T T' 0 gd a e⟩
    | some d =>
      simp only [under, board, closed, hJ, Option.isSome_some, Option.filter_some, if_true, Option.elim, _root_.Common.lawWith_map, PMF.map_comp]
      refine Coupled.map ((close B j v y d J _ _ T T' 0 gd a hJ e).mono (fun r r' q => ?_) le_rfl le_rfl)
      refine ⟨?_, ga 0, rfl, rfl, e₁, fun u' h => up h fun c => (h ((dn _).2 (.inr ⟨c, nofun⟩))).elim, q.2⟩
      simp only [comp, only_eq, map_sub, e₂ v (not_done a)]
      rw [← only_eq, ← only_eq r'.1.1, q.1]
  | respond j v i =>
    obtain ⟨J, hJ⟩ := Option.ne_none_iff_exists'.1 (gd.who v j a.1).2.2.2
    simp only [under, board, hJ, Option.elim, _root_.Common.lawWith_map, PMF.map_comp]
    exact Coupled.map ((resp B j v i J _ _ T T' gd a hJ e).mono (fun r r' q => ⟨q.1, gd, rfl, rfl, e₁, e₂, q.2⟩) le_rfl le_rfl)
  | _ =>
    simp only [under, board, lawWith_pure, PMF.pure_map]
    exact Coupled.pure ⟨rfl, gd, rfl, rfl, e₁, e₂, e⟩
/-- It is enough to compare the codes with the cells outside F and F' fixed. -/
theorem run_le_of_pin (F F' : Sort' → Prop) {c c' : Code R} {D}
    (e : ∀ h, run g C Cs (c.via (pin (fun z => F z.1) h)) D ≤ run g C Cs (c'.via (pin (fun z => F' z.1) h)) D) : run g C Cs c D ≤ run g C Cs c' D :=
  score_le_of_pin _ (fun z => F z.1) (fun z => F' z.1) fun h => by simpa only [board_via] using e h
theorem one_in (F : Sort' → Prop) (h : Full R) {k} (c : F k) (x : Ix p k) : (one k x).via (pin (fun z => F z.1) h) = one k x := by
  rw [one, via_call, pin, if_pos c]
theorem one_out (F : Sort' → Prop) (h : Full R) {k} (c : ¬ F k) (x : Ix p k) : (one k x).via (pin (fun z => F z.1) h) = pure (h ⟨k, x⟩) := by
  rw [one, via_call, pin, if_neg c]

/-! ## The codes -/
variable (C Cs)
/-- The guards of a family of kits. -/
def guardsAt {I : Type} [Fintype I] (P₁ P₂ P₃ P₄ : I → Prop) (κ : I → Name) : OnBits R (I → Guards R) := do
  let y ← many .cover P₁ κ; let k ← many .key P₂ κ; let s ← many .screen P₃ κ; let f ← many .factor P₄ κ
  pure fun i => glue (y i) (k i) (s i) (f i)
/-- The guards in a full table. -/
def gdOf (h : Full R) (κ : Name) : Guards R := glue (h ⟨.cover, κ⟩) (h ⟨.key, κ⟩) (h ⟨.screen, κ⟩) (h ⟨.factor, κ⟩)
def guardsFor (x : p.Req) : OnBits R (Fin p.most → Slot R → Guards R) :=
  let P (z : Fin p.most × Slot R) := z.1 ∈ x.wires ∧ z.2.val < x.slots
  curry <$> guardsAt P P P P fun z => nameOf x.kits z.1 z.2
def rowsOf (x : p.Req) (J : Job R) (G : Fin p.most → Slot R → Guards R) (r : Of R .streams) (a : p.Helper) : Rows R :=
  sentBy x a (points C' x J G a - ∑ j ∈ x.signers \ Cs, r a j)
/-- The terms of l, cut, on the streams r. -/
def termOf (r : Of R .streams) (v : View p) (l : p.Signer) : Msg R := clip (terms (weigh v.list.coin.1 C (r · l)) v + kv g v l)
/-- Pads are gone. -/
def code₁ : Code R where
  hand a x J := do let G ← guardsFor x; (rowsOf C' Cs x J G · a) <$> one .streams x
  close m _ _ v := (fun r => (∑ l ∈ hon Cs v, termOf g C r v l, m)) <$> one .streams v.list.coin.1
  resp _ j v i := (fun r => response (weigh v.list.coin.1 C (r · j)) v i + lockOf g v i j) <$> one .streams v.list.coin.1
/-- The sum of the cut terms: h takes what the others leave of T. -/
def mix (v : View p) (h : p.Signer) (T : Parts R R.P) (t : p.Signer → p.Signer → R.P) : Msg R :=
  (T.1, T.2.1, fun o => ∑ l ∈ hon Cs v, cut (Sums.split (hon Cs v) h T.2.2.1 t l o), T.2.2.2)
/-- The shares on the streams r, with those of β_l a from c. -/
def laid (x : p.Req) (r : Of R .streams) (c : Fin p.most × Slot R → Of R .share) (l : p.Signer) (s : Slot R) : Rows R
  | .factorScreen o l' => if o ∈ x.wires ∧ l' ∈ x.signers then c (o, s) l l' else 0
  | z => weigh x C (r · l) s z
def late (J : Job R) (j : p.Signer) (v : View p) (i : ℕ) : OnBits R (Vec 5 Fq) := do
  let x := v.list.coin.1; let ρ ← one .rows x; let r ← one .streams x
  let Z := modq (∑ t, J.vault.noise x (v.list.at i).attempt t).1 + modq (scale (chal v i) J.key.2.1)
  pure (Sums.split (hon Cs v) ((hon Cs v).min.getD j) (Z - response (restOf C x J ρ) v i) (fun l => response (weigh x C (r · l)) v i) j + lockOf g v i j)
def three (x : p.Req) : OnBits R (Of R .rows × Of R .streams × (Fin p.most × Slot R → Of R .share)) := do
  pure (← one .rows x, ← one .streams x, ← many .share (fun _ => True) fun z : Fin p.most × Slot R => (x, nameOf x.kits z.1 z.2))
/-- Rows are cells of their own. -/
def code₂ : Code R where
  hand a x _ := (fun y => sentBy x a (y.1 a)) <$> three x
  close m J j v := do
    let x := v.list.coin.1; let G ← guardsFor x
    (fun y => (mix Cs v ((hon Cs v).min.getD j) (terms (held x J G - restOf C x J y.1) v + ∑ l ∈ hon Cs v, kv g v l)
      (fun l => (terms (laid C x y.2.1 y.2.2 l) v + kv g v l).2.2.1), m)) <$> three x
  resp := late g C Cs
def kitAt (v : View p) (i : Fin 16) : Name := (v.list.at i).kit
/-- Each message reads the cells of its own positions only. -/
def code₃ : Code R where
  hand a x _ := (fun ρ => sentBy x a (ρ a)) <$> one .rows x
  close m J j v := do
    let x := v.list.coin.1; let ρ ← one .rows x; let r ← one .streams x
    let Γ ← guardsAt (fun i : Fin 16 => Masks v i ∨ Opens v i) (fun i => Opens v i ∨ Answers v i) (fun i => Opens v i ∨ Answers v i) (fun i => Answers v i) (kitAt v)
    let c ← many .share (fun i : Fin 16 => Answers v i) fun i => (x, kitAt v i)
    pure (mix Cs v ((hon Cs v).min.getD j) (totals J v Γ - terms (restOf C x J ρ) v + ∑ l ∈ hon Cs v, kv g v l)
      (fun l o => (terms (laid C x r 0 l) v + kv g v l).2.2.1 o + ∑ i, c i l o), m)
  resp := late g C Cs
/-- Sum.closing on given draws. -/
def closeWith (m : Vals R) (J : Job R) (j : p.Signer) (v : View p) (ρ : Of R .rows) (W : Fin 16 → R.P) (E kk : Fin 16 → R.P × R.K) (f : Fin 16 → Factors R)
    (t : p.Signer → p.Signer → R.P) : Msg R × Vals R :=
  let l := v.list; let y := said R v
  let mk := update m.1 l fun i => if Masks v i then withNumber (W i) (J.number v i) else m.1 l i
  let op := update m.2 l fun i => if Opens v i then E i else m.2 l i
  let ω (i : Fin 16) := (y.2 i).1 - (op l i).1 + (kk i).1 * (mk l i - (said R (before v)).1 i)
  let T : Parts R R.P := (mk l, op l, fun o => ∑ i : Fin 16, if Answers v i then (f i).1 o * ω i else 0,
    fun i o c => (f i).2 o c * ((y.2 i).2 + ((op l i).2 - if J.Passes v i then (kk i).2 else 0) + if c then (kk i).2 else 0))
  (mix Cs v j (T - terms (restOf C l.coin.1 J ρ) v + ∑ l ∈ hon Cs v, kv g v l) t, mk, op)
/-- Covers, screens, factors and shares are fresh. The keys come from get. -/
def code₄ (get : View p → OnBits R (Fin 16 → R.P × R.K)) : Code R where
  hand a x _ := (fun ρ => sentBy x a (ρ a)) <$> one .rows x
  close m J j v := do
    let ρ ← one .rows v.list.coin.1; let kk ← get v
    let W ← sample (unif (Fin 16 → R.P)); let E ← sample (unif (Fin 16 → R.P × R.K)); let f ← sample (unif (Fin 16 → Factors R))
    closeWith g C Cs m J j v ρ W E kk f <$> sample (unif (p.Signer → p.Signer → R.P))
  resp := late g C Cs
def keyCells (v : View p) : OnBits R (Fin 16 → R.P × R.K) := many .key (fun i : Fin 16 => Answers v i) (kitAt v)
def keyDraws (_ : View p) : OnBits R (Fin 16 → R.P × R.K) := sample (unif (Fin 16 → R.P × R.K))

end LargeFew.Wire.Fresh
