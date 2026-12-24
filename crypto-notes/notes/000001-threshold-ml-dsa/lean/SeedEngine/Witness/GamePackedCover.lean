import SeedEngine.Witness.GamePacked
import SeedEngine.Proof.Game.Top
import SeedEngine.Proof.CoversWords
/-! # Control in the game: covers

A bundle carries two open places with the value zero. With no covers the first honest message at the bundle is zero. With covers
it is a hidden value times a unit, so it is zero at most half of the time, and by the theorem the same holds in the ideal world
up to the bound. The control is against the simulator of the theorem and not against all uses of the functionality. -/
noncomputable section
namespace SeedEngine.Witness.Bundle
open Common Finset Function Classical Setting Proof.Promise
open Small (Z Dg residues_Z card_Dg)
open scoped ENNReal

/-- **No covers.** The messages at bundles are the bare terms. -/
def noCovers (G : Setting) [G.Chosen] : G.Profile → Engine G := relabel fun _ t => { t with cover := 0 }

/-- Two open places with the value zero. -/
@[reducible] def zeroRole : Place → G.Role res
  | (some _, _) => .idle
  | (none, _) => .opened univ ⟨[], []⟩ .fixed

/-- The program, with its bundle in round 1. -/
abbrev zeros : G.Program := prog zeroRole (fun p => if p.1 = none then 1 else 0) fun _ => none

/-- No place is matched, and the hidden stream is the rest. -/
def plain : G.Matching := ⟨0, fun t => t G.plus, 0, 0⟩

theorem zeros_good : zeros.Good plain (profile zeros) := by
  have no : ∀ p, ¬ zeros.Matched p := fun ⟨a, _⟩ => by cases a <;> exact id
  have sealed : zeros.Sealed := fun ⟨a, _⟩ => by cases a <;> trivial
  have same : ∀ h h', plain.Alike h h' → h = h' := fun h h' k => by
    have : h.t = h'.t := funext fun U => by
      by_cases e : U = G.plus
      exacts [e ▸ k.2.1, known_eq k.1 e]
    obtain ⟨-, -, a, b⟩ := k
    cases h; cases h'; cases this; cases a; cases b; congr; exact Subsingleton.elim _ _
  refine ⟨shape (n := 1) (fun _ => rfl) (fun ⟨a, s⟩ => ?_) nofun fun s => ⟨_, .inr rfl, nofun, nofun⟩,
    separates fun _ _ => ⟨nofun, fun _ => nofun⟩, fun _ _ _ c => c.elim, fun t => ?_, fun _ _ _ _ _ _ _ _ k => absurd k (no _),
    ⟨fun h h' _ k => ?_, fun _ _ => sealed⟩, fun h h' x named r _ k _ => ?_, fun k => absurd sealed k, fun k => absurd k not_linked⟩
  · cases a
    exacts [⟨⟨le_rfl, ⟨Subset.refl _, by simp, fun _ => by simp⟩, ⟨nofun, nofun⟩, .odd (), rfl⟩, one_le_two⟩, ⟨rfl, Nat.zero_le _⟩]
  · exact ⟨fun b k _ => by simpa [plain, pick] using k, fun m => ⟨t G.plus, by simp [plain, pick], fun p k => absurd k (no p)⟩⟩
  · obtain rfl := same _ _ k
    refine ⟨fun x x' e e' ⟨a, _⟩ ⟨S, φ, k⟩ => ?_, fun e e' ⟨a, _⟩ S term ws cut k => ?_, by simp, by simp, by simp⟩ <;>
      cases a <;> cases k
    simp [Program.truth, Program.form, Program.linear]
  · obtain rfl := same _ _ k
    simp

/-- The known streams that are zero. -/
def zero : G.Table := ⟨0, fun _ _ => ⟨0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩

/-- The honest holders draw their salts. -/
def salts : Prog G.Call (Call.Ans G) (Fin 4 → Dg) := do
  let _ ← call (Call.fix fun _ => zero)
  let a : Option Dg ← call (Call.draw (G := G) 1)
  let b : Option Dg ← call (Call.draw (G := G) 2)
  let c : Option Dg ← call (Call.draw (G := G) 3)
  pure fun j => (if j = 1 then a else if j = 2 then b else c).getD default

/-- They form the name, and holder 1 sends round 1. The event: its message at the bundle is zero. -/
def firstMessage (x : Fin 4 → Dg) : Prog G.Call (Call.Ans G) Prop := do
  let _ ← call (Call.start (G := G) 1 x 0)
  let u : Option (Dg × (Fin 4 → G.Mac)) ← call (Call.start (G := G) 2 x 0)
  let w : Option (Dg × (Fin 4 → G.Mac)) ← call (Call.start (G := G) 3 x 0)
  let s : G.Sent ← call (Call.join (G := G) 1 1 ((u.map fun r => r.2 1).getD 0 + (w.map fun r => r.2 1).getD 0) fun _ => ())
  pure (∃ m : G.Msg, s = .round m ∧ m (.bundle ()) = 0)

/-- The environment. -/
def attack : Prog G.Call (Call.Ans G) Prop := salts >>= fun x => call (Call.hash (.name x)) >>= fun _ => firstMessage x

/-- The state after the salts are drawn. -/
def Ready (t : G.Table) (x : Fin 4 → Dg) (s : G.Real) : Prop :=
  s.hid = t ∧ s.known = some (fun _ => zero) ∧ ∀ i : Fin 4, i ≠ 0 → s.salt i = some (x i) ∧ s.count i = 1

variable {eng : Engine G} (same : ∀ c s, runOf s c = none → eng c s = engine (profile zeros) c s)
include same

theorem ends_same {c s T Q} (e : runOf s c = none) (h : Ends (engine (profile zeros) c s) T Q) : Ends (eng c s) T Q :=
  same c s e ▸ h

theorem salts_run (t : G.Table) : Runs eng salts (begin t) (fun _ => none) fun x s T => T = (fun _ => none) ∧ Ready t x s := by
  refine runs_call.2 (ends_same same rfl (ends_fix (X := profile zeros) ?_))
  dsimp only [begin, Option.getD]
  refine runs_call.2 (ends_same same rfl (ends_draw (by decide) rfl fun a => ?_))
  dsimp only
  refine runs_call.2 (ends_same same rfl (ends_draw (by decide) rfl fun b => ?_))
  dsimp only
  refine runs_call.2 (ends_same same rfl (ends_draw (by decide) rfl fun c => ?_))
  exact ⟨rfl, rfl, rfl, fun i hi => by fin_cases i <;> simp at hi ⊢⟩

theorem message_run {t : G.Table} {x s T rid} {E : Prop} (hs : Ready t x s) (hT : T (.name x) = some rid)
    (join : ∀ (L : G.Live) (s' : G.Real) T' y Q, s'.runs 1 1 = .joining L → L.req.prog = zeros → L.view = ⟨rid, []⟩ →
      s'.table zeros = t.mix zero → y = ∑ j ∈ univ.erase 1, (t.mix zero).join rid j 1 →
      (∀ m s'', (m (.bundle ()) = 0 ↔ E) → Q (.round m, s'') T') → Ends (eng (.join 1 1 y fun _ => ()) s') T' Q) :
    Runs eng (firstMessage x) s T fun a _ _ => a ↔ E := by
  obtain ⟨h₁, h₂, h₃⟩ := hs
  have fits : ∀ i salt address store, salt = some (x i) →
      Request.Fits (G := G) ⟨zeros, x, fun _ c => c.elim⟩ i salt 0 address store := fun i _ _ _ e =>
    ⟨mem_univ _, e, trivial, fun _ l => l.elim, fun _ c => c.elim, fun _ c => c.elim⟩
  refine runs_call.2 (ends_same same rfl (ends_start rfl (fits _ _ _ _ (h₃ 1 (by decide)).1) fun r₁ T₁ k₁ g₁ => ?_))
  dsimp only
  refine runs_call.2 (ends_same same rfl (ends_start rfl (fits _ _ _ _ (by simpa using (h₃ 2 (by decide)).1)) fun r₂ T₂ k₂ g₂ => ?_))
  dsimp only
  refine runs_call.2 (ends_same same rfl (ends_start rfl (fits _ _ _ _ (by simpa using (h₃ 3 (by decide)).1)) fun r₃ T₃ k₃ g₃ => ?_))
  obtain rfl := g₁.eq hT k₁
  obtain rfl := g₂.eq k₁ k₂
  obtain rfl := g₃.eq k₂ k₃
  have tb : s.table zeros = t.mix zero := by simp only [Real.table, h₁, h₂, Option.getD_some]
  refine runs_call.2 (join (opening s 1 ⟨zeros, x, fun _ c => c.elim⟩ 0 r₃) _ _ _ _ (by simp [put, (h₃ 1 (by decide)).2]) rfl rfl tb ?_
    fun m _ e => ⟨fun ⟨_, a, b⟩ => by cases a; exact e.1 b, fun k => ⟨m, rfl, e.2 k⟩⟩)
  rw [show (univ : Finset (Fin 4)).erase 1 = {0, 2, 3} by decide, sum_insert (by decide), sum_pair (by decide),
    show (t.mix zero).join r₃ 0 1 = 0 from if_neg fun k => k 0 (by simp) (by simp), zero_add, ← tb]
  simp [Real.table]
omit same

/-- The message at the bundle is the cover. -/
theorem sending_cover {L : G.Live} {rid : Dg} (hr : L.req.prog = zeros) (hv : L.view = ⟨rid, []⟩) (t : G.Table) :
    ∃ m : G.Msg, (sending (profile zeros) L t 1 ()).1 = .round m ∧ m (.bundle ()) = covering zeros t ⟨rid, []⟩ 1 (.bundle ()) := by
  have lt : L.view.len < L.req.prog.last := by rw [hr, hv]; exact Nat.zero_lt_two.trans_eq last_eq.symm
  refine ⟨L.message t 1 () 0, by rw [sending, if_pos lt], ?_⟩
  have w : zeros.when (.bundle ()) = L.view.len + 1 ∧ (1 : Fin 4) ∈ zeros.senders (.bundle ()) :=
    ⟨by rw [hv]; exact when_bundle fun _ => rfl, mem_univ _⟩
  have net : ∀ p o h e, zeros.net p o h e = 0 := fun ⟨a, _⟩ o h e => by
    cases a <;> simp [Program.net, Program.form, Program.linear, Program.masked]
  simp only [Live.message, Live.padded, hr, if_pos w, Program.owner, reduceCtorEq, and_false, if_false, Program.cut, Program.term,
    Program.joined, net, map_zero, sum_const_zero, mul_zero, Option.map_some, Option.getD_some, zero_add, add_zero]
  rw [hv]
  exact if_pos ⟨_, rfl⟩

/-- The cover of holder 1 is zero exactly if the value of the one hidden key is zero. -/
theorem cover_zero (t : G.Table) (rid : Dg) :
    covering zeros (t.mix zero) ⟨rid, []⟩ 1 (.bundle ()) = 0 ↔ t.cover (0 + 1 : ℕ) rid {1, 2, 3} () = 0 := by
  simp only [covering, Slots.cover]
  rw [sum_eq_single_of_mem {1, 2, 3} (by simp only [mem_filter, mem_powersetCard]; decide) fun B hB ne => ?_]
  · rw [(Proof.Cover.word_unit _ (by decide)).mul_left_eq_zero]
    simp only [Table.mix]
    rw [if_pos (by decide)]
    rfl
  · simp only [mem_filter, mem_powersetCard] at hB
    simp only [Table.mix]
    rw [if_neg fun d => ne (eq_of_subset_of_card_le (fun j hj => ?_) (by rw [hB.1.1.2]; decide))]
    · exact zero_mul _
    have : j ≠ 0 := fun e => disjoint_singleton_right.1 d (e ▸ hj)
    revert this; fin_cases j <;> simp

theorem variant_sure : (realWith (profile zeros) (noCovers G (profile zeros))).law attack True = 1 := by
  have same : ∀ c s, runOf s c = none → noCovers G (profile zeros) c s = engine (profile zeros) c s := fun c s e => by
    simp only [noCovers, relabel, e]
  refine sure fun t => ((salts_run same t).mono fun x s T k => ?_).bind
  refine runs_call.2 (ends_same same rfl fun rid T' e _ => ?_)
  refine (message_run (E := True) same k.2 e fun L s' T' y Q a b c d f g => ?_).mono fun _ _ _ k => k.2 trivial
  refine ends_relabel (L := L) (by simp only [runOf, a]) (ends_join a (by rw [b]) ?_ ?_)
  · rw [f, b, c, Real.table, Option.getD_some, mix_self, d]
  · simp only [Real.table, Option.getD_some, mix_self]
    obtain ⟨m, e₁, e₂⟩ := sending_cover b c { s'.hid.mix (s'.known.getD (fun _ => s'.hid) L.req.prog) with cover := 0 }
    rw [e₁]
    exact g m _ (by simp [e₂, covering, Slots.cover])

theorem real_half : (real (profile zeros)).law attack True ≤ 1 / 2 := by
  have same : ∀ c s, runOf s c = none → engine (profile zeros) c s = engine (profile zeros) c s := fun _ _ _ => rfl
  let E (t : G.Table) (rid : Dg) : Prop := t.cover (0 + 1 : ℕ) rid {1, 2, 3} () = 0
  have one (t : G.Table) : mean (lawWith (under (ro (Hash.law G)) (engine (profile zeros))) attack (begin t, fun _ => none))
      (fun r => ind r.1) ≤ mean (unif Dg) fun rid => ind (E t rid) := by
    rw [attack, mean_lawWith_seq]
    refine mean_le _ fun ⟨x, s, T⟩ hr => ?_
    obtain ⟨rfl, k⟩ := (salts_run same t).support _ hr
    rw [mean_lawWith_call_seq, under, mean_map]
    simp only [engine, mean_lawWith_map, lawWith_call]
    rw [ro_none _ rfl, mean_map]
    refine mean_mono _ fun rid _ => mean_le _ fun r hr => ind_mono ((message_run (E := E t rid) same k (update_self ..)
      fun L s' T' y Q a b c d f g => ?_).support r hr).1
    refine ends_join a (by rw [b]) (by rw [f, b, c, d]) ?_
    obtain ⟨m, e₁, e₂⟩ := sending_cover b c (s'.table L.req.prog)
    dsimp only
    rw [e₁]
    exact g m _ (by rw [e₂, b, d, cover_zero])
  have half (rid : Dg) : mean (unif G.Table) (fun t => ind (E t rid)) ≤ 1 / 2 := by
    let e : G.Table ≃ G.Table := ⟨fun t => { t with cover := t.cover + 1 }, fun t => { t with cover := t.cover - 1 },
      fun t => by simp, fun t => by simp⟩
    rw [ENNReal.le_div_iff_mul_le (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), mul_two]
    nth_rewrite 2 [← mean_unif_equiv e]
    rw [← mean_add]
    refine mean_le_one _ fun t => ?_
    by_cases a : E t rid
    · rw [ind_pos a, ind_neg, add_zero]
      show ¬ t.cover _ rid _ () + 1 = 0
      rw [a, zero_add]; exact one_ne_zero
    · rw [ind_neg a, zero_add]; exact ind_le_one _
  rw [Env.law_true]
  have all : mean (unif G.Table) (fun t => mean (unif Dg) fun rid => ind (E t rid)) ≤ 1 / 2 := by
    rw [mean_comm]
    exact mean_le _ fun rid _ => half rid
  refine le_trans ((mean_bind _ _ _).trans_le (mean_mono _ fun t _ => ?_)) all
  exact ((mean_map _ _ _).trans (mean_pure _ _)).trans_le (one t)

/-- **Without covers the claim of the theorem fails,** on a setting and a profile that meet all its premises. -/
theorem covers_needed : ¬ RealizesWith noCovers := fun k => by
  have calls : attack.Calls (fun _ => true) 40 := by
    simp [attack, salts, firstMessage, Prog.Calls, call, bind, Prog.bind, pure]
  have b : Counts.Bound ⟨40, 40, 40, 40, 40⟩ attack := by
    refine ⟨?_, ?_, ?_, ?_, .taken ?_⟩ <;> exact calls.of_le fun _ _ => rfl
  have res : ∀ c ∈ (profile zeros).used, q ≤ residues (G.ring c).Λ := fun c hc => by rw [mem_singleton.1 hc]; exact residues_Z.ge
  have un : ∀ x y, (profile zeros).parse x = some y → ¬ y.prog.Linked := fun x y e => by cases e; exact not_linked
  have a₁ := (abs_apply_sub_le _ _ True).trans (k G ok _ _ (profile_ok zeros_good) q 0 (by decide) res (.inr un) _ attack _ b)
  have a₂ := (abs_apply_sub_le _ _ True).trans
    (Proof.Game.realizes G ok _ _ (profile_ok zeros_good) q 0 (by decide) res (.inr un) _ attack _ b)
  have lt : bound (profile zeros) ⟨40, 40, 40, 40, 40⟩ q 0 < 1 / 4 := by
    simp only [bound, Counts.all, Counts.calls, Profile.perCall, sum_singleton, Fintype.card_fin, card_Dg, ZMod.card, parts]
    rw [show residues (G.ring (.odd ())).Λ = q from residues_Z]
    norm_num
  have h := ENNReal.toReal_mono (by simp) real_half
  rw [variant_sure] at a₁
  simp only [ENNReal.toReal_one, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at a₁ h
  have := abs_le.1 a₁
  have := abs_le.1 a₂
  linarith [this.1, this.2, (abs_le.1 a₁).2]

end SeedEngine.Witness.Bundle
