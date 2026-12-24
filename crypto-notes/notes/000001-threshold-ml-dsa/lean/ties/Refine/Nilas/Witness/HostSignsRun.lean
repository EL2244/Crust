import Refine.Nilas.Witness.HostSignsPath
import Refine.Nilas.Proof.Signs.Bytes
import Nilas.Witness.NetworkParts
/-! # The ends of the honest session, on all tables and draws -/
noncomputable section
namespace Refine.Nilas.Code
open Aeneas Aeneas.Std Result Common Rust nilas Classical Function
open _root_.Nilas (Network.Draws Network.Quiet)
open _root_.Nilas.Network (values)
set_option maxRecDepth 10000
variable {Y : Setting}

theorem two_facts {set : ℕ} (hs : set = 65 ∨ set = 87) {z z' : Bytes} (hz : z.length = if set = 65 then 1952 else 2592)
    (hz' : z'.length = if set = 65 then 1952 else 2592) (ne : z ≠ z') :
    let x := bytes (slice (encodeList set ⟨2, 2, 0, [z, z']⟩)).val
    ListGood x ∧ listOf x = (⟨2, 2, 0, [z, z']⟩, set) := by
  obtain ⟨l, wf, e⟩ := Witness.listOf_encode (L := ⟨2, 2, 0, [z, z']⟩) hs ⟨le_rfl, le_rfl, (by decide : 2 ≤ 128), Nat.two_pow_pos 64, rfl⟩
    fun k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> assumption
  rw [bytes_slice (l.trans_le (by dsimp only; split <;> decide))]
  exact ⟨⟨wf, by rw [e]; simpa using ne⟩, e⟩
theorem two_sub {S : Type} [CommRing S] (r) (x₁ p₁ x₂ p₂ : Vec 6 S) :
    Nilas.turned r [x₁ + p₁, x₂ + p₂] - Nilas.turned r [p₁, p₂] = Nilas.turned r [x₁, x₂] :=
  Nilas.turned_add_sub r [(x₁, p₁), (x₂, p₂)] Prod.fst Prod.snd
theorem answer_ok (hB : 2402 ≤ Y.P.B) {g : Y.Table} {a} {r : Nilas.Run Bytes Y.P.b} {o n ops y op cm β got x} (ho : r.opened = some o)
    (he : r.nonces n = some ⟨y, op, cm, some β⟩) (hl : ops.length = Y.P.T) (h1 : r.count = 1 ∧ r.answered = 0 ∧ r.ledger = fun _ => 0)
    (hg : ((o.S.zip ops).map fun x => (g (.nonce o.kid x.1 x.2) : Dig × Pad Y.P.b)) = got) (hd : got.map (·.1) = β.ds)
    (hx : β.sum - Nilas.turned β.g (got.map (·.2)) = x) :
    let c := sampleInBall (g (.h (take 48 (g (.h (β.mu ++ w1Encode (ShortLived.steered Y.P.R a.2 (ShortLived.dec x))))))))
    Nilas.Gives g (Nilas.answer Y.P a n ops r) (.ok (Nilas.response β.g o.r c y r.s (r.place o.S)),
      { r with
        nonces := update r.nonces n none, spent := ⟨y, op, cm, some β⟩ :: r.spent,
        ledger := fun j => r.ledger j + ShortLived.charge c j, answered := 1 }) := by
  have := Nilas.answer_gives Y.P g a ho he hl (by omega) hg hd hx
  dsimp only at this
  rw [if_pos fun j => by
    rw [h1.1, h1.2.1, h1.2.2]
    exact (Nat.zero_add _).trans_le ((ShortLived.chargeBounds _ j).2.trans (Nat.mul_le_mul_right (2 ^ 32) hB)), h1.2.1] at this
  exact this

/-- The signature of a quiet session passes the games' verifier. -/
theorem quiet_passes (g : Y.Table) (a : Rho × Mat) (R : ℤ) (r e : Fin 128 → ZMod 512) (s y : ℕ → Common.Pair) (W : Vec 6 Fq) :
    let t := Nilas.turned r [image a.2 (s 1), image a.2 (s 2)]
    let ct := take 48 (g (.h (take 64 (g (.h (take 64 (g (.h (PK.of a t).encode)) ++ Nilas.formatted [] []))) ++
      w1Encode (ShortLived.steered R a.2 W))))
    let c := sampleInBall (g (.h ct)); let z := modq ((Nilas.responses e r c [1, 2] s y).sum + Nilas.unit (ShortLived.pick R a.2 W))
    let E := Nilas.noise a.2 c e r [1, 2] s y W
    let σ : Sig := ⟨ct, z, Nilas.hintsFor (a.2.app z - scale c (scaleUp (high t))) (ShortLived.steered R a.2 W)⟩
    size (centred E) < 261888 ∧ size (centred z) < 524288 - 196 ∧ weight (Nilas.hintsFor
      (W + rot (ShortLived.pick R a.2 W).val (ShortLived.column a.2) - E) (ShortLived.steered R a.2 W)) ≤ 55 →
    Fips204.Derived.Valid σ ∧ Common.fixed g (accepts Nilas.hashH 55 (PK.of a t) (Nilas.formatted [] []) σ) = PMF.pure True := by
  intro t ct c z E σ ⟨hE, hz, hh⟩
  have he : a.2.app z - scale c (scaleUp (high t)) = W + rot (ShortLived.pick R a.2 W).val (ShortLived.column a.2) - E :=
    Nilas.honestSum a.2 c _ e r [1, 2] s y W
  have light : weight σ.h ≤ 55 := by simp only [σ, he]; exact hh
  have reach : (fun i => useHint (σ.h i) ((a.2.app z - scale c (scaleUp (high t))) i)) = ShortLived.steered R a.2 W := funext fun i => by
    have := congrFun (useHint_makeHint_vec (r := W + rot (ShortLived.pick R a.2 W).val (ShortLived.column a.2) - E) hE) i
    rw [sub_add_cancel] at this
    simpa only [σ, he, ShortLived.steered, Nilas.hintsFor, makeHint_form, sub_add_cancel] using this
  refine ⟨⟨by simp only [σ, ct, take, List.length_take, List.length_ofFn]; rfl, hz, light⟩, ?_⟩
  rw [Nilas.accepts_via, Nilas.fixed_via_hashH, Nilas.fixed_accepts]
  exact congrArg PMF.pure (eq_true ⟨⟨hz, congrArg (fun w => take 48 (g (.h (_ ++ w1Encode w)))) reach.symm⟩, light⟩)

variable (g : Y.Table) (a : Rho × Mat) (L : Nilas.Committee Bytes)
/-- The statement on the key of two shares under two openings. -/
def statementOf (s₁ : Common.Pair) (u₁ : Seed) (s₂ : Common.Pair) (u₂ : Seed) : Nilas.Vouch :=
  ⟨g (.list L), [1, 2], PK.of a (Nilas.turned (g (.turn (g (.key (g (.list L)) [1, 2]
    [(g (.share (g (.list L)) 1 u₁)).1, (g (.share (g (.list L)) 2 u₂)).1] 0 ⟨0, 0, []⟩)))) [image a.2 s₁, image a.2 s₂]), ⟨0, 0, []⟩⟩
/-- What an end shows, for the lots l, the draws d and the model's vouches. -/
def EndShows (l : ℕ → LotE) (d : Network.Draws) (σ₁ σ₂ : Option Bytes) (v : (Ends × NotesE) × Nilas.State Y.P Y.I) : Prop :=
  let w := values job a g Y.row.R L d; let st := statementOf g a L (d.s 1) (d.op 1) (d.s 2) (d.op 2)
  (st.pk = w.pk ∧ PK.of a v.1.1.1 = w.pk ∧ v.1.1.2.1 = got (vouched σ₁) ∧ v.1.1.2.2.1 = got (vouched σ₂)) ∧
  (Calm Y a d w → v.1.1.2.2.2.z = w.z ∧ Fips204.Derived.Valid v.1.1.2.2.2 ∧
    Common.fixed g (accepts Nilas.hashH 55 w.pk (Nilas.formatted [] []) v.1.1.2.2.2) = PMF.pure True) ∧
  v.1.2.coins = coined 1 σ₂ (coined 0 σ₁ []) ∧ v.2.corrupt = [] ∧
  v.2.log = [(1, st, Nilas.formatted [] []), (0, st, Nilas.formatted [] [])] ∧
  ∀ ℓ < 2, ∃ n ∈ v.1.2.runs ℓ, ∃ z ∈ v.2.runs ℓ, (n.stage = 2 ∧ z.answered = 1) ∧
    ((z.s, z.op) = (d.s (ℓ + 1), d.op (ℓ + 1)) ∧ ∃ e ∈ z.spent, (e.y, e.op) = (d.y (ℓ + 1), d.op' (ℓ + 1))) ∧
    (n.drawn z).1 = (l ℓ).drawn Y.shareFrom (d.s (ℓ + 1), d.op (ℓ + 1)) ∧
    (n.drawn z).2 0 = some ((l (ℓ + 2)).drawn Y.nonceFrom (d.y (ℓ + 1), d.op' (ℓ + 1)))

theorem session_ends (h1 : 1 ≤ Y.zBits) (hT : Y.T = 2) (hs : Y.set = 65 ∨ Y.set = 87) (cap : 0 < Y.P.cap) (hB : 2402 ≤ Y.P.B) (hb : Y.row.b ≤ 16)
    {z z' : Bytes} (hz : z.length = if Y.set = 65 then 1952 else 2592) (hz' : z'.length = if Y.set = 65 then 1952 else 2592)
    (ne : z ≠ z') (k₀ k₁ : Kept) : let keys : List (Bytes × Kept) := [(z, k₀), (z', k₁)]
    let signs (p : ℕ) (st : Nilas.Vouch) := (Common.fixed g ((Nilas.signBy Y.P Y.I p
      (Nilas.formatted Nilas.vouchContext st.bytes)).via (Nilas.signing Y.P Y.I keys))).support
    ∃ F : LotE → Common.Pair → Seed → LotE → Common.Pair → Seed → Option Bytes → Option Bytes → LotE → Common.Pair → Seed → LotE →
        Common.Pair → Seed → (Ends × NotesE) × Nilas.State Y.P Y.I,
      (∀ v, v ∈ ends g a keys (session Y (a, [z, z'])) ⟨[], fun _ => none, 0, []⟩ ⟨keys, [], fun _ => none, 0, []⟩ ↔
        ∃ l₀ s₁ u₁, (l₀.2 ∈ (keeping Y.shareFrom).support ∧ s₁ ∈ Y.row.share.support) ∧
        ∃ l₁ s₂ u₂, (l₁.2 ∈ (keeping Y.shareFrom).support ∧ s₂ ∈ Y.row.share.support) ∧
        ∃ σ₁, σ₁ ∈ signs 0 (statementOf g a ⟨2, 2, 0, [z, z']⟩ s₁ u₁ s₂ u₂) ∧
        ∃ σ₂, σ₂ ∈ signs 1 (statementOf g a ⟨2, 2, 0, [z, z']⟩ s₁ u₁ s₂ u₂) ∧
        ∃ l₂ y₁ v₁, (l₂.2 ∈ (keeping Y.nonceFrom).support ∧ y₁ ∈ Y.row.nonce.support) ∧
        ∃ l₃ y₂ v₂, (l₃.2 ∈ (keeping Y.nonceFrom).support ∧ y₂ ∈ Y.row.nonce.support) ∧
          v = F l₀ s₁ u₁ l₁ s₂ u₂ σ₁ σ₂ l₂ y₁ v₁ l₃ y₂ v₂) ∧
      ∀ (l : ℕ → LotE) (d : Network.Draws) σ₁ σ₂, d.salt = 0 → d.salt' = 0 → EndShows g a ⟨2, 2, 0, [z, z']⟩ l d σ₁ σ₂
        (F (l 0) (d.s 1) (d.op 1) (l 1) (d.s 2) (d.op 2) σ₁ σ₂ (l 2) (d.y 1) (d.op' 1) (l 3) (d.y 2) (d.op' 2)) := by
  intro keys signs
  obtain ⟨wf, eL⟩ := two_facts hs hz hz' ne
  have okL : (⟨2, 2, 0, [z, z']⟩ : Nilas.Committee Bytes).Ok := by simp [Nilas.Committee.Ok]
  have no : ∀ {p : ℕ}, p ∉ ([] : List ℕ) := List.not_mem_nil
  have ops (u v : Seed) : openingsOf Y.T (bytes (slice (List.ofFn u ++ List.ofFn v)).val) = some [u, v] := hT ▸ two_openings u v
  have set (i : ℕ) (hi : i ∈ [1, 2]) : Nilas.SignerSet Y.P.T ⟨2, 2, 0, [z, z']⟩ [1, 2] i := ⟨hT.symm, by simp, by simp, hi⟩
  apply Exists.intro
  constructor
  · intro v
    unfold session
    rw [Witness.terms_plain]
    dsimp only
    refine (ends_offer 1 rfl ⟨wf, by rw [eL]⟩ (congrArg Prod.fst eL) rfl ⟨no, okL, hT.symm, rfl⟩).trans
      (exists₃_congr fun l₀ s₁ u₁ => and_congr_right fun c₀ => ?_)
    refine (ends_offer 2 rfl ⟨wf, by rw [eL]⟩ (congrArg Prod.fst eL) rfl ⟨no, okL, hT.symm, rfl⟩).trans
      (exists₃_congr fun l₁ s₂ u₂ => and_congr_right fun c₁ => ?_)
    refine (ends_point _).trans ((ends_point _).trans ((ends_point _).trans ?_))
    dsimp only [got_ok]
    rw [Witness.offerOf_bytes, Witness.offerOf_bytes]
    dsimp only [List.map]
    refine (ends_open rfl rfl no no ⟨(opening_facts _ rfl _).1, rfl⟩ (opening_facts _ rfl _).2.1
      ((congrArg (openOf · _) hT).trans (opening_facts _ rfl _).2.2) (by
        rw [Witness.terms_plain]; exact Nilas.open_passes Y.P g _ _ rfl (set 1 (by simp)) hT.symm rfl (by simp))).trans ?_
    refine (ends_open rfl rfl no no ⟨(opening_facts _ rfl _).1, rfl⟩ (opening_facts _ rfl _).2.1
      ((congrArg (openOf · _) hT).trans (opening_facts _ rfl _).2.2) (by
        rw [Witness.terms_plain]; exact Nilas.open_passes Y.P g _ _ rfl (set 2 (by simp)) hT.symm rfl (by simp))).trans ?_
    dsimp only [got_ok]
    refine (ends_finish rfl rfl no no rfl (ops _ _) (Nilas.finish_passes Y.P g a rfl rfl hT.symm rfl rfl (two_sub ..))).trans
      (exists_congr fun σ₁ => and_congr_right fun _ => ?_)
    refine (ends_finish rfl rfl no no rfl (ops _ _) (Nilas.finish_passes Y.P g a rfl rfl hT.symm rfl rfl (two_sub ..))).trans
      (exists_congr fun σ₂ => and_congr_right fun _ => ?_)
    refine (ends_commit rfl rfl no no (.inr rfl) rfl cap).trans (exists₃_congr fun l₂ y₁ v₁ => and_congr_right fun c₂ => ?_)
    refine (ends_commit rfl rfl no no (.inr rfl) rfl cap).trans (exists₃_congr fun l₃ y₂ v₂ => and_congr_right fun c₃ => ?_)
    refine (ends_point _).trans ((ends_point _).trans ?_)
    dsimp only [got_ok]
    rw [fix_ofFn u₁, fix_ofFn u₂, two_sub]
    refine (ends_point (.h _)).trans ((ends_point (.h _)).trans ((ends_point _).trans ?_))
    rw [Witness.commitmentOf_bytes, Witness.commitmentOf_bytes]
    dsimp only [List.map]
    refine (ends_reveal rfl rfl no no ⟨rfl, rfl⟩ ((congrArg (revealOf · _ _) hT).trans (message_facts hb _ rfl _)) (by
      rw [slice_nil]; exact Nilas.reveal_passes Y.P g a _ _ _ rfl rfl rfl hT.symm rfl rfl cap (Nat.zero_le _)) rfl).trans ?_
    refine (ends_reveal rfl rfl no no ⟨rfl, rfl⟩ ((congrArg (revealOf · _ _) hT).trans (message_facts hb _ rfl _)) (by
      rw [slice_nil]; exact Nilas.reveal_passes Y.P g a _ _ _ rfl rfl rfl hT.symm rfl rfl cap (Nat.zero_le _)) rfl).trans ?_
    dsimp only [got_ok]
    refine (ends_answer rfl rfl no no ⟨rfl, rfl⟩ (ops _ _) (by
      exact answer_ok hB rfl rfl hT.symm ⟨rfl, rfl, rfl⟩ rfl rfl (two_sub ..))).trans ?_
    refine (ends_answer rfl rfl no no ⟨rfl, rfl⟩ (ops _ _) (by
      exact answer_ok hB rfl rfl hT.symm ⟨rfl, rfl, rfl⟩ rfl rfl (two_sub ..))).trans ?_
    refine (ends_point _).trans ((ends_point _).trans ?_)
    dsimp only [got_ok]
    rw [fix_ofFn v₁, fix_ofFn v₂, two_sub, slice_nil]
    refine (ends_point (.h _)).trans ((ends_point (.h _)).trans ?_)
    exact ends_pure
  · intro l d σ₁ σ₂ e₁ e₂
    obtain ⟨s, op, salt, y, op', salt'⟩ := d
    obtain rfl : salt = 0 := e₁
    obtain rfl : salt' = 0 := e₂
    have two (u v w : Vec 5 ℤ) : u + v + w = [u, v].sum + w := by simp
    unfold EndShows Calm Network.Quiet values
    dsimp only [job]
    rw [← Nilas.Network.image_secret]
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun ⟨q, fit⟩ => ?_, rfl, rfl, rfl, fun ℓ h => ?_⟩
    · rw [Signs.responseOf_bytes h1 (by exact fit _ (.head _)), Signs.responseOf_bytes h1 (by exact fit _ (.tail _ (.head _))), two]
      exact ⟨rfl, quiet_passes g a Y.row.R _ _ s y _ q⟩
    obtain rfl | rfl : ℓ = 0 ∨ ℓ = 1 := by omega
    all_goals exact ⟨_, rfl, _, rfl, ⟨rfl, rfl⟩, ⟨rfl, _, .head _, rfl⟩, rfl, rfl⟩
theorem calm_at (ok : Y.Ok) (hT : Y.T = 2) (w : Network.Draws) (h : ∀ i, size (w.s i).1 ≤ 1 ∧ size (w.s i).2 ≤ 1) :
    let y : ℕ → Common.Pair := fun i => if i = 1 then Nilas.Network.cancel (values job a g Y.row.R L w).g else 0
    (∀ i, w.s i ∈ Y.row.share.support ∧ y i ∈ Y.row.nonce.support) ∧ Calm Y a { w with y := y } (values job a g Y.row.R L { w with y := y }) := by
  intro y
  have row := List.mem_of_find?_eq_some ok
  have one (i) : size (y i).1 ≤ 1 ∧ size (y i).2 ≤ 1 := by
    simp only [y]; split_ifs
    exacts [⟨Nilas.Network.size_cancel _, by simp [Nilas.Network.cancel, size_zero]⟩, by simp [size_zero]]
  have bits : 50 < 2 ^ (Y.zBits - 1) ∧ 9 ≤ Y.row.b ∧ Y.row.R ≤ 250000 := by
    obtain ⟨T, r, K, ids⟩ := Y
    obtain rfl : T = 2 := hT
    obtain rfl : ShortLived.rows[0] = r := Option.some.inj ok
    exact (by decide : 50 < 2 ^ (18 - 1) ∧ 9 ≤ ShortLived.rows[0].b ∧ ShortLived.rows[0].R ≤ 250000)
  refine ⟨fun i => ⟨(Nilas.Network.rows_small _ row _ (h i).1 (h i).2).1, (Nilas.Network.rows_small _ row _ (one i).1 (one i).2).2⟩, ?_,
    fun z hz => ?_⟩
  · have calm (o) := Nilas.Network.quiet bits.2.1 bits.2.2 a.2 o (values job a g Y.row.R L w).g (values job a g Y.row.R L w).r
      (i := 1) (S := [2]) (by simp) (by simp) w.s ⟨
        (Nilas.Network.size_list_sum (B := 1) _ _ fun x _ => (size_rot ..).trans_le (h _).1).trans (by simp),
        (Nilas.Network.size_list_sum (B := 1) _ _ fun x _ => (size_rot ..).trans_le (h _).2).trans (by simp)⟩
    unfold Network.Quiet
    unfold values at calm ⊢
    dsimp only at calm ⊢
    exact calm _
  · obtain ⟨o, ho⟩ : ∃ o, (values job a g Y.row.R L { w with y := y }).c = sampleInBall o := by
      unfold values; dsimp only; exact ⟨_, Eq.refl _⟩
    rw [ho] at hz
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hz
    have u := size_scale_challenge_int o ((size_rot (Nilas.turn (values job a g Y.row.R L { w with y := y }).r x.2) _).trans_le (h x.1).1)
    exact ((size_add_le _ _).trans (add_le_add ((size_rot ..).trans_le (one _).1) u)).trans_lt bits.1
end Refine.Nilas.Code
