import Refine.SeedEngineFirm.Statement.HonestBatch
import Refine.SeedEngineFirm.Proof.Honest.Rows.Parts
/-! # Honest batches: each point as a function of seeds, replies and gifts -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Parts
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem operand_bit local_bit)
open Refine.SeedEngineFirm.Proof.Safe (batch_of flows moves mem_moves has_public public_in link_ok now_eq no_second bang_set bang_sub)
open Rows (linear_congr add_left allDrawn_eq drawnAt halts_loop Fed coefficient_lt formed_eq formable_fed)
variable {aes : Cipher} {k : keys.Keys} {rid : Bytes} {P : Plan} {j c c' d d' n w : ℕ} {y m m' : Mem} {v : Vec}

/-- The points of holder j for the values v of the set U. -/
def ofSet (P : Plan) (j w U : ℕ) (v : Vec) : Vec :=
  .k ((List.range (node P w).count.val).map fun i => v.ks.getD i 0 * phi (pointE (deg P)) (slotE P.terms (node P w).slot.val) U j)
/-- The point of a wire, from the drawn points y and from what m holds of replies and of gifts for the rounds before c. -/
inductive Traced (P : Plan) (j : ℕ) (y : Mem) (c : ℕ) (m : Mem) : ℕ → Vec → Prop
  | drawn {w : ℕ} : SeedEngineFirm.IsDrawn P w → Traced P j y c m w (y.points w)
  | kept {w p a : ℕ} {u v} : keptAs P w = some (p, a) → a < w → (step P p).public = some u → (shown P u.val).given = false →
      (m.publics u.val).There → v.There → Traced P j y c m a v → Traced P j y c m w (v.add (m.publics u.val))
  | set {w : ℕ} {U v} : (node P w).op = .OfSet U → (node P w).ready.val < c → ((m.values w).There → m.values w = v) →
      Traced P j y c m w (ofSet P j w U.val v)
  | sum {w : ℕ} (X : ℕ → Vec) : Local (node P w).op → (∀ U, (node P w).op ≠ .OfSet U) → (∀ a ∈ operands (node P w).op, a < w ∧ (X a).There) →
      (∀ a ∈ operands (node P w).op, Traced P j y c m a (X a)) →
      (∀ p ∈ coefficients (node P w).op, (m.publics p).There ∧ (shown P p).ready.val < c) → Traced P j y c m w (linear (node P w) X m.publics)
  | given {w : ℕ} : (node P w).op = .Given → (node P w).ready.val < c → (node P w).ring ≠ .K → (m.points w).There → Traced P j y c m w (m.points w)
/-- m' keeps the replies of m, and on the wires under n the gifts for the rounds before c. -/
structure Keeps (P : Plan) (c n : ℕ) (m m' : Mem) : Prop where
  publics : ∀ u, (m.publics u).There → (shown P u).given = false ∨ (shown P u).ready.val < c → m'.publics u = m.publics u
  values : ∀ w < n, ∀ U, (node P w).op = .OfSet U → (node P w).ready.val < c → (m'.values w).There → m'.values w = m.values w
  points : ∀ w < n, (node P w).op = .Given → (node P w).ready.val < c → (node P w).ring ≠ .K → m'.points w = m.points w
theorem Traced.mono (h : Traced P j y c m w v) (K : Keeps P c n m m') (le : c ≤ c') (hw : w < n) : Traced P j y c' m' w v := by
  induction h with
  | drawn d => exact .drawn d
  | kept e lt s g t t' _ ih => exact K.publics _ t (.inl g) ▸ .kept e lt s g (K.publics _ t (.inl g) ▸ t) t' (ih (lt.trans hw))
  | set e r q => exact .set e (r.trans_le le) fun t => have := K.values _ hw _ e r t; this.trans (q (this ▸ t))
  | sum X l no lt _ p ih =>
    rw [← linear_congr (fun _ _ => rfl) fun u hu => K.publics u (p u hu).1 (.inr (p u hu).2)]
    exact .sum X l no lt (fun a ha => ih a ha ((lt a ha).1.trans hw)) fun u hu =>
      ⟨K.publics u (p u hu).1 (.inr (p u hu).2) ▸ (p u hu).1, (p u hu).2.trans_le le⟩
  | given e r q t => exact K.points _ hw e r q ▸ .given e (r.trans_le le) q (K.points _ hw e r q ▸ t)
/-- The memory of a party after c passes over the sums and d replies. -/
structure Sound (P : Plan) (j : ℕ) (y : Mem) (c d : ℕ) (m : Mem) : Prop where
  points : ∀ w < P.nodes.val.length, (node P w).op ≠ .Given → (m.points w).There → Traced P j y c m w (m.points w)
  values : ∀ w < P.nodes.val.length, SeedEngineFirm.IsDrawn P w → (m.values w).There → m.values w = y.values w
  replies : ∀ p < P.steps.val.length, ∀ u ∈ (step P p).public, (m.publics u.val).There → (step P p).round.val ≤ d
theorem Sound.next (S : Sound P j y c d m) (K : Keeps P c n m m') (le : c ≤ c') (le' : d ≤ d')
    (a : ∀ w < P.nodes.val.length, (node P w).op ≠ .Given → (m'.points w).There → w < n ∧ m'.points w = m.points w ∨ Traced P j y c' m' w (m'.points w))
    (b : ∀ w < P.nodes.val.length, SeedEngineFirm.IsDrawn P w → (m'.values w).There → m'.values w = m.values w ∨ m'.values w = y.values w)
    (e : ∀ p < P.steps.val.length, ∀ u ∈ (step P p).public, (m'.publics u.val).There → (m.publics u.val).There ∨ (step P p).round.val ≤ d') :
    Sound P j y c' d' m' :=
  ⟨fun w hw g t => (a w hw g t).elim (fun q => q.2 ▸ (S.points w hw g (q.2 ▸ t)).mono K le q.1) id,
    fun w hw g t => (b w hw g t).elim (fun q => q.trans (S.values w hw g (q ▸ t))) id,
    fun p hp u hu t => (e p hp u hu t).elim (fun q => (S.replies p hp u hu q).trans le') id⟩
/-- m' keeps the public vectors of m, and its gifts on the wires under n. -/
structure Stays (P : Plan) (n : ℕ) (m m' : Mem) : Prop where
  publics : ∀ u, (m.publics u).There ∨ (shown P u).given → m'.publics u = m.publics u
  values : ∀ w < n, ∀ U, (node P w).op = .OfSet U → m'.values w = m.values w
  points : ∀ w < n, (node P w).op = .Given → (node P w).ring ≠ .K → m'.points w = m.points w
theorem Stays.refl : Stays P n m m := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem Stays.trans {a b e : Mem} (h : Stays P n a b) (g : Stays P n b e) : Stays P n a e :=
  ⟨fun u t => (g.publics u (t.imp_left fun t => h.publics u (.inl t) ▸ t)).trans (h.publics u t),
    fun w hw U q => (g.values w hw U q).trans (h.values w hw U q), fun w hw q r => (g.points w hw q r).trans (h.points w hw q r)⟩
theorem Stays.keeps (h : Stays P n m m') : Keeps P c n m m' :=
  ⟨fun u t _ => h.publics u (.inl t), fun w hw U q _ _ => h.values w hw U q, fun w hw q _ r => h.points w hw q r⟩
/-- A step keeps the memory sound, and keeps what was given. -/
def Moves (P : Plan) (j : ℕ) (y : Mem) (c d c' d' : ℕ) (m m' : Mem) : Prop :=
  Sound P j y c d m → Sound P j y c' d' m' ∧ ∀ n, Stays P n m m'
theorem Moves.refl (le : c ≤ c') : Moves P j y c d c' d m m := fun S =>
  ⟨S.next Stays.refl.keeps le le_rfl (fun _ hw _ _ => .inl ⟨hw, rfl⟩) (fun _ _ _ _ => .inl rfl) fun _ _ _ _ => .inl, fun _ => .refl⟩
theorem Moves.trans {a b e : Mem} {c'' d''} (h : Moves P j y c d c' d' a b) (g : Moves P j y c' d' c'' d'' b e) : Moves P j y c d c'' d'' a e :=
  fun S => (g (h S).1).imp_right fun q n => ((h S).2 n).trans (q n)

/-! ## Changes that no sum reads -/
/-- Only given points over K and values on shown wires change. -/
def Quiet (P : Plan) (m m' : Mem) : Prop := m'.publics = m.publics ∧
  (∀ w, ¬ ((node P w).op = .Given ∧ (node P w).ring = .K) → m'.points w = m.points w) ∧ ∀ w, (node P w).op ≠ .Shown → m'.values w = m.values w
theorem Quiet.refl : Quiet P m m := ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem Quiet.trans {a b e : Mem} (h : Quiet P a b) (g : Quiet P b e) : Quiet P a e :=
  ⟨g.1.trans h.1, fun w q => (g.2.1 w q).trans (h.2.1 w q), fun w q => (g.2.2 w q).trans (h.2.2 w q)⟩
theorem quiet_foldl {α : Type} {f : Mem → α → Mem} {l : List α} (h : ∀ m, ∀ a ∈ l, Quiet P m (f m a)) (m : Mem) : Quiet P m (l.foldl f m) :=
  List.foldlRecOn (motive := Quiet P m) l f .refl fun a q b hb => q.trans (h a b hb)
theorem Quiet.moves (h : Quiet P m m') : Moves P j y c d c d m m' := fun S =>
  have st (n) : Stays P n m m' := ⟨fun _ _ => h.1 ▸ rfl, fun w _ U q => h.2.2 w (by simp [q]), fun w _ _ r => h.2.1 w fun q => r q.2⟩
  ⟨S.next (st P.nodes.val.length).keeps le_rfl le_rfl (fun w hw g _ => .inl ⟨hw, h.2.1 w fun q => g q.1⟩)
    (fun w _ ⟨_, _, q⟩ _ => .inl (h.2.2 w (by simp [q]))) fun _ _ _ _ t => .inl (h.1 ▸ t), st⟩
theorem quiet_value (e : (node P w).op = .Shown) {hd} : Quiet P m { m with values := update m.values w v, handed := hd } :=
  ⟨rfl, fun _ _ => rfl, fun u q => update_of_ne (fun t : u = w => q (t ▸ e)) ..⟩
theorem list_shown (F : FirmOk P) {D} (hD : D ∈ dealers P) : LinkOk P ∧ (node P (listWire P D)).op = .Shown := by
  obtain ⟨l, hl⟩ : ∃ l, l ∈ P.link := by
    cases e : P.link with
    | none => simp [dealers, e] at hD
    | some l => exact ⟨l, rfl⟩
  have L := link_ok F hl
  have I := (L.dealers D hD).list
  obtain ⟨a, o, -, e⟩ := Safe.masked_of (F.steps _ I.1) (.inr ⟨_, I.2.1⟩)
  exact ⟨L, by rw [listWire, e]; exact (Batch.Proof.Safe.out_facts (F.steps _ I.1) e).2.2.1⟩
theorem quiet_dealer {me f} (h : ∀ m, ∀ D ∈ dealers P, Quiet P m (f m D)) : Quiet P m (asDealer P me f m) :=
  quiet_foldl (fun m D hD => h m D (List.mem_of_mem_filter hD)) m
theorem quiet_start (E : Entered P) {me} : Quiet P m (linkStart P me m) :=
  quiet_dealer fun _ D hD => quiet_foldl (fun _ u hu => quiet_value (E D hD u hu).1) _
theorem quiet_rows (F : FirmOk P) {z} : Quiet P m (linkRows P z m).2 := by
  simp only [linkRows]
  cases z.coin with
  | none => exact .refl
  | some c =>
    refine ⟨rfl, fun w n => ?_, fun _ _ => rfl⟩
    have ne {u c} (g : IsGiven P u c) : w ≠ u := fun e => n (e ▸ ⟨g.2, g.1.2.1⟩)
    refine List.foldlRecOn (motive := fun v : ℕ → Vec => v w = m.points w) _ _ (List.foldlRecOn (motive := fun v : ℕ → Vec =>
      v w = m.points w) _ _ rfl fun v h D hD => ?_) fun v h D hD => (update_of_ne (ne ((list_shown F hD).1.dealers D hD).rows.2.2.2) ..).trans h
    have R := ((list_shown F hD).1.dealers D hD).rows
    simp only [firstLine, update_of_ne (ne R.1), update_of_ne (ne R.2.1), update_of_ne (ne R.2.2.1), h]
theorem quiet_link {x : Party} (F : FirmOk x.plan) {a} (e : x.linkStep = .ok a) :
    ∃ m o, a.2 = { x with mem := m, link := o } ∧ (Entered x.plan → Quiet x.plan x.mem m) := by
  unfold Party.linkStep at e
  split at e
  · cases e; exact ⟨_, _, rfl, fun _ => .refl⟩
  split at e
  · obtain rfl := halts_pure.1 (need_bind.1 e).2
    split
    · rename_i q
      unfold linkSums at q
      split at q <;> cases q
      exact ⟨_, _, rfl, fun E => quiet_dealer fun _ D hD => quiet_foldl (fun _ u hu => quiet_value (E D hD u hu).2) _⟩
    · exact ⟨_, _, rfl, fun _ => .refl⟩
  split at e
  · obtain ⟨b, q, e⟩ := draws_bind.1 (need_bind.1 e).2
    obtain rfl := halts_pure.1 e
    simp only [linkProve] at q
    split at q <;> cases q
    exact ⟨_, _, rfl, fun _ => quiet_dealer fun _ D hD => quiet_value (list_shown F hD).2⟩
  split at e
  · obtain rfl := halts_pure.1 (need_bind.1 e).2
    exact ⟨_, _, rfl, fun _ => quiet_rows F⟩
  · cases e; exact ⟨_, _, rfl, fun _ => .refl⟩

/-! ## Sums and draws -/
theorem feeds (N : NodeOk P w) : (∀ a ∈ operands (node P w).op, (node P a).ready.val ≤ (node P w).ready.val ∧ (node P a).ring ≠ .K) ∧
    ∀ p ∈ coefficients (node P w).op, (shown P p).ready.val ≤ (node P w).ready.val := by
  have N := N.2.2.2.2
  have f {a} (h : Feeds P w a) : (node P a).ready.val ≤ (node P w).ready.val ∧ (node P a).ring ≠ .K := ⟨h.2.2.1, by simp [h.2.1]⟩
  generalize (node P w).op = op at *
  cases op with
  | Xor a b => simpa [operands, coefficients] using And.intro (f N.2.1.1) (f N.2.2.1)
  | Not a => simpa [operands, coefficients] using f N.2.1
  | And a p | Flip a p => simpa [operands, coefficients] using And.intro (f N.2.1.1) N.2.2.2
  | Sum l => exact ⟨List.forall_mem_map.2 fun a ha => f (N.2.2 a ha).1, nofun⟩
  | Concat l => exact ⟨List.forall_mem_map.2 fun a ha => f (N.2.2 a ha).1, nofun⟩
  | Low a => obtain ⟨-, -, ⟨n, e⟩, -, r, -⟩ := N; simpa [operands, coefficients, e] using r
  | Pick l p => exact ⟨List.forall_mem_map.2 fun a ha => f (N.2.2.2.2.2.2.1 a ha), by simpa [coefficients] using N.2.2.2.2.2.1⟩
  | _ => simp [operands, coefficients]
theorem formed_moves (F : Framed P) (hw : w < P.nodes.val.length) (l : Local (node P w).op) (r : (node P w).ready.val < c) (f : Formable P m w j) :
    Moves P j y c d c d m (formed P m w j) := fun S => by
  have N := F.nodes w hw
  have ng : (node P w).op ≠ .Given := fun e => by rw [e] at l; exact l
  obtain ⟨v, e1, e2, e3, e4⟩ : ∃ v, (formed P m w j).points = update m.points w v ∧ (formed P m w j).publics = m.publics ∧
      (∀ u, u ≠ w ∨ (∃ U, (node P w).op = .OfSet U) → (formed P m w j).values u = m.values u) ∧ Traced P j y c m w v := by
    by_cases s : ∃ U, (node P w).op = .OfSet U
    · obtain ⟨U, s⟩ := s
      exact ⟨ofSet P j w U.val (m.values w), by simp only [formed, s]; rfl, by simp only [formed, s], fun _ _ => by simp only [formed, s],
        .set s r fun _ => rfl⟩
    · have no := not_exists.1 s
      obtain ⟨a, b, -⟩ := formed_eq (m := m) (j := j) no
      have fe := formable_fed no f
      refine ⟨_, a, b, fun u hu => ?_, .sum _ l no (fun a ha => ⟨Terms.before N a ha, fe.1 a ha⟩) (fun a ha => ?_) fun p hp =>
        ⟨fe.2 p hp, ((feeds N).2 p hp).trans_lt r⟩⟩
      · unfold formed; dsimp only; split
        · rfl
        · dsimp only; split
          exacts [update_of_ne (hu.resolve_right s) .., rfl]
      · by_cases g : (node P a).op = .Given
        · exact .given g (((feeds N).1 a ha).1.trans_lt r) ((feeds N).1 a ha).2 (fe.1 a ha)
        · exact S.points a ((Terms.before N a ha).trans hw) g (fe.1 a ha)
  have st (n) : Stays P n m (formed P m w j) := ⟨fun _ _ => e2 ▸ rfl, fun u _ U q => e3 u (by
    by_cases t : u = w
    exacts [.inr ⟨U, t ▸ q⟩, .inl t]), fun u _ q _ => e1 ▸ update_of_ne (fun t : u = w => ng (t ▸ q)) ..⟩
  refine ⟨S.next (st P.nodes.val.length).keeps le_rfl le_rfl (fun u hu _ _ => ?_) (fun u _ ⟨_, _, q⟩ _ => .inl (e3 u (.inl fun t => ?_))) fun _ _ _ _ t => .inl (e2 ▸ t), st⟩
  · by_cases t : u = w
    · subst t; rw [e1, update_self]; exact .inr (e4.mono (st P.nodes.val.length).keeps le_rfl hw)
    · exact .inl ⟨hu, e1 ▸ update_of_ne t ..⟩
  · rw [← t, q] at l; exact l
theorem drawn_moves (F : FirmOk P) (b : P.run = false) (u : Use) :
    Moves P j (allDrawn aes P k [rid]) c d c d m (Batch.drawn aes P k u rid m) := fun S => by
  have zero {w r a} (hw : w < P.nodes.val.length) (e : (node P w).op = .Drawn r a) : (region P r.val).«name».1.val = 0 := by
    have N := (F.nodes w hw).2.2.2.2
    rw [e] at N
    exact ((batch_of F b).draw.2.regions _ (region_eq N.1 ▸ List.getElem_mem N.1)).1
  have st (n) : Stays P n m (Batch.drawn aes P k u rid m) :=
    ⟨fun _ _ => rfl, fun w _ U q => by simp only [Batch.drawn, drawnOn, q], fun w _ q _ => by simp only [Batch.drawn, drawnOn, q]⟩
  refine ⟨S.next (st P.nodes.val.length).keeps le_rfl le_rfl (fun w hw _ _ => ?_) (fun w hw ⟨r, a, q⟩ _ => ?_) fun _ _ _ _ => .inl, st⟩
  · by_cases q : ∃ r a, (node P w).op = .Drawn r a ∧ (region P r.val).stream = u
    · obtain ⟨r, a, q, t⟩ := q
      have : (Batch.drawn aes P k u rid m).points w = (allDrawn aes P k [rid]).points w := by
        simp [allDrawn_eq q, drawnAt, zero hw q, Batch.drawn, drawnOn, q, t]
      exact .inr (this ▸ .drawn ⟨r, a, q⟩)
    · refine .inl ⟨hw, ?_⟩
      simp only [Batch.drawn, drawnOn]
      split
      · exact if_neg fun t => q ⟨_, _, ‹_›, t⟩
      · exact absurd ‹_› (no_second F hw _ _)
      · rfl
  · simp only [Batch.drawn, drawnOn, allDrawn, q, zero hw q]
    split
    · exact .inr (by simp [‹_ ∧ _›.2])
    · exact .inl rfl

end Refine.SeedEngineFirm.Honest.Parts
