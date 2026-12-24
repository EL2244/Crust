import Selection.Spec.Digest
import Selection.Proof.Single.Defs
import Faest.Proof.Bits
/-! From key-only forgery on strings to key-only forgery on messages. -/
namespace Selection.Single
open Faest Scheme
open Faest.Prog hiding pure bind
variable {S : Scheme} {n : Nat} {α β γ : Type}
namespace Digest

abbrev Digests (n : Nat) := List (Bits × BitVec n)

def dig (μ : Bits) (e : Digests n) : P0 (BitVec n × Digests n) :=
  match e.lookup μ with
  | some y => .pure (y, e)
  | none => (bits n).bind fun y => .pure (y, (μ, y) :: e)

/-- All oracles of the game on messages. -/
def msgRom (f : S.Others) (n : Nat) : Handler (S.MsgSig n) Sig.empty (Digests n × Cache S)
  | .fn q, s => (rom f q s.2).bind fun r => .pure (r.1, s.1, r.2)
  | .digest μ, s => (dig μ s.1).bind fun r => .pure (r.1, r.2, s.2)

theorem comp_lazyDigest (f : S.Others) : comp (S.lazyDigest n) (rom f) = msgRom f n := by
  funext q s
  cases q with
  | fn q => simp [comp, lazyDigest, msgRom]
  | digest μ =>
    simp only [comp, lazyDigest, msgRom, dig]
    cases List.lookup μ s.1 <;> simp

theorem probMsgROM_eq (f : S.Others) (p : Prog (S.MsgSig n) Bool) :
    S.probMsgROM n f p = (p.simulate (msgRom f n) ([], {})).expect fun r => ind (r.1 = true) := by
  simp only [probMsgROM, probROM_eq, bind_eq, pure_eq, run_bind, run_pure, expect_bind, expect_pure]
  simp only [run, simulate_simulate, comp_lazyDigest, expect_bind, expect_pure]

theorem simulate_fns (f : S.Others) (p : Prog S.All α) (s : Digests n × Cache S) :
    (S.fns n p).simulate (msgRom f n) s = (run f p s.2).bind fun r => .pure (r.1, s.1, r.2) := by
  induction p generalizing s with
  | pure a => rfl
  | unif j k ih => exact congrArg (Prog.unif j) (funext fun i => ih i s)
  | query q k ih =>
    simp only [fns, run, ask] at ih
    simp [fns, run, ask, msgRom, ih]

/-- The oracles that the forger on messages offers to the forger on strings. -/
def viaRom (f : S.Others) (n : Nat) : Handler S.All Sig.empty (Digests n × Cache S) :=
  fun q s => (S.viaDigest n q).simulate (msgRom f n) s

theorem viaRom_last (f : S.Others) (ι μ ctr) (s : Digests n × Cache S) :
    viaRom f n (.last ι μ ctr) s = (dig μ s.1).bind fun d =>
      (rom f (.last ι (toBits d.1) ctr) s.2).bind fun r => .pure (r.1, d.2, r.2) := by
  simp [viaRom, viaDigest, ask, msgRom]
theorem viaRom_g (f : S.Others) (j x) (s : Digests n × Cache S) :
    viaRom f n (.g j x) s = (rom f (.g j x) s.2).bind fun r => .pure (r.1, s.1, r.2) := by
  simp [viaRom, viaDigest, ask, msgRom]

/-- The game on messages after key generation, with the final table of digests. -/
def msgRest (f : S.Others) (n : Nat) (A : Prog S.All (Bits × S.Signature)) (pk : S.PK) : P0 (Bool × Digests n) :=
  (A.simulate (viaRom f n) ([], {})).bind fun r => (dig r.1.1 r.2.1).bind fun d =>
    (run f (S.check pk (toBits d.1) r.1.2) r.2.2).bind fun x => .pure (x.1, d.2)

theorem probMsgROM_msgForger (f : S.Others) (B : S.PK → Prog S.All (Bits × S.Signature)) :
    S.probMsgROM n f (S.nmaMsgGame n (S.msgForger n B)) =
      (ev f S.gen).expect fun g => (msgRest f n (B g.1) g.1).expect fun r => ind (r.1 = true) := by
  simp only [probMsgROM_eq, nmaMsgGame, bind_eq, simulate_bind, simulate_fns, run_others, expect_bind, expect_pure,
    msgForger, simulate_lift, ask, simulate_query, simulate_pure, msgRom, msgRest]
  rfl

theorem probROM_nmaGame (f : S.Others) (B : S.PK → Prog S.All (Bits × S.Signature)) :
    S.probROM f (S.nmaGame B) = (ev f S.gen).expect fun g =>
      ((run f (B g.1) {}).bind fun r => run f (S.check g.1 r.1.1 r.1.2) r.2).expect fun r => ind (r.1 = true) := by
  simp only [probROM_eq, nmaGame, bind_eq, run_bind, run_others, expect_bind, expect_pure]

theorem rom_g (f : S.Others) (j x) (c : Cache S) : rom f (.g j x) c =
    match c.g.lookup (j, x) with
    | some y => .pure (y, c)
    | none => (bits S.γ).bind fun y => .pure (y, { c with g := ((j, x), y) :: c.g }) := by
  simp only [rom, lazy]; cases List.lookup (j, x) c.g <;> rfl
theorem rom_last (f : S.Others) (ι μ ctr) (c : Cache S) : rom f (.last ι μ ctr) c =
    match c.last.lookup (ι, μ, ctr) with
    | some y => .pure (y, c)
    | none => (bits S.h).bind fun y => .pure (y, { c with last := ((ι, μ, ctr), y) :: c.last }) := by
  simp only [rom, lazy]; cases List.lookup (ι, μ, ctr) c.last <;> rfl

theorem simLe_bits {R : α → β → Prop} {bad} {m} {a : BitVec m → α} {b : BitVec m → β} (h : ∀ y, R (a y) (b y)) :
    SimLe R bad ((bits m).bind fun y => .pure (a y)) ((bits m).bind fun y => .pure (b y)) := by
  intro f₁ f₂ _ _ hr _
  simp only [expect_bind, expect_pure]
  exact expect_mono _ fun y => hr _ _ (h y)

theorem simLe_bind_right {R : α → β → Prop} {bad} {p : P0 α} {p' : P0 γ} {g : γ → P0 β}
    (h : All (fun x => SimLe R bad p (g x)) p') : SimLe R bad p (p'.bind g) := by
  intro f₁ f₂ h1 h2 hr hb
  rw [expect_bind]
  exact le_expect_on h fun x hx => hx f₁ f₂ h1 h2 hr hb

theorem simLe_map_right {R : α → β → Prop} {bad} {p : P0 α} {p' : P0 γ} {g : γ → β}
    (h : SimLe (fun a x => R a (g x)) (fun _ => False) p p') : SimLe R bad p (p'.bind fun x => .pure (g x)) := by
  have := h.bind (g₁ := .pure) (g₂ := fun x => .pure (g x)) (R' := R) (bad' := bad)
    (fun _ _ h => SimLe.pure h) (fun _ h => h.elim)
  rwa [bind_pure'] at this

theorem simLe_g (f : S.Others) (j x) {c c' : Cache S} (h : c.g = c'.g) :
    SimLe (fun a b => a.1 = b.1 ∧ a.2.g = b.2.g ∧ a.2.last = c.last ∧ b.2.last = c'.last) (fun _ => False)
      (rom f (.g j x) c) (rom f (.g j x) c') := by
  rw [rom_g, rom_g, ← h]
  split
  · exact SimLe.pure ⟨rfl, h, rfl, rfl⟩
  · exact simLe_bits fun y => ⟨rfl, rfl, rfl, rfl⟩

theorem simLe_last (f : S.Others) {ι μ μ' ctr} {c c' : Cache S}
    (h : c.last.lookup (ι, μ, ctr) = c'.last.lookup (ι, μ', ctr)) :
    SimLe (fun a b => a.1 = b.1 ∧ a.2.g = c.g ∧ b.2.g = c'.g ∧ ((a.2.last = c.last ∧ b.2.last = c'.last) ∨
        ∃ y, a.2.last = ((ι, μ, ctr), y) :: c.last ∧ b.2.last = ((ι, μ', ctr), y) :: c'.last)) (fun _ => False)
      (rom f (.last ι μ ctr) c) (rom f (.last ι μ' ctr) c') := by
  rw [rom_last, rom_last, ← h]
  split
  · exact SimLe.pure ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  · exact simLe_bits fun y => ⟨rfl, rfl, rfl, .inr ⟨y, rfl, rfl⟩⟩

/-! ## The verifier -/

def Agree (μ μ' : Bits) (c c' : Cache S) : Prop :=
  c.g = c'.g ∧ ∀ ι ctr, c.last.lookup (ι, μ, ctr) = c'.last.lookup (ι, μ', ctr)

theorem simLe_check (hS : S.IgnoresString) (f : S.Others) (pk σ) {μ μ'} {c c' : Cache S} (h : Agree μ μ' c c') :
    SimLe (fun a b => a.1 = b.1) (fun _ => False) (run f (S.check pk μ σ) c) (run f (S.check pk μ' σ) c') := by
  simp only [run, check, simulate_lift, hS pk μ' μ σ]
  refine (SimLe.simulate (R := Agree μ μ') (bad := fun _ => False) (fun _ _ h => h.elim) ?_ _ h).mono
    (fun _ _ h => .inl h.1) fun _ h => h
  intro q c c' h _
  cases q with
  | other q => exact SimLe.pure ⟨rfl, h⟩
  | g j x =>
    erw [simulate_ask, simulate_ask]
    exact (simLe_g f j x h.1).mono (fun a b ⟨h1, h2, h3, h4⟩ => .inl ⟨h1, h2, by rw [h3, h4]; exact h.2⟩) fun _ h => h
  | last ι ctr =>
    erw [simulate_ask, simulate_ask]
    refine (simLe_last f (h.2 ι ctr)).mono (fun a b ⟨h1, h2, h3, h4⟩ => .inl ⟨h1, by rw [h2, h3, h.1], ?_⟩) fun _ h => h
    rcases h4 with ⟨h4, h5⟩ | ⟨y, h4, h5⟩
    · rw [h4, h5]; exact h.2
    · intro ι' ctr'
      rw [h4, h5]
      simp only [List.lookup_cons, h.2 ι' ctr']
      by_cases e : ι' = ι ∧ ctr' = ctr
      · obtain ⟨rfl, rfl⟩ := e; simp
      · rw [show ((ι', μ, ctr') == (ι, μ, ctr)) = false by simpa using fun a b => e ⟨a, b⟩,
          show ((ι', μ', ctr') == (ι, μ', ctr)) = false by simpa using fun a b => e ⟨a, b⟩]

/-! ## The forger -/

def Collides (e : Digests n) : Prop := ¬(e.map (·.2)).Nodup

def Rel (c : Cache S) (s : Digests n × Cache S) : Prop :=
  c.g = s.2.g ∧
  (∀ ι μ ctr, c.last.lookup (ι, μ, ctr) = (s.1.lookup μ).bind fun y => s.2.last.lookup (ι, toBits y, ctr)) ∧
  ∀ ι y ctr, y ∉ s.1.map (·.2) → s.2.last.lookup (ι, toBits y, ctr) = none

theorem mem_of_lookup {e : Digests n} {μ y} (h : e.lookup μ = some y) : (μ, y) ∈ e := by
  induction e with
  | nil => cases h
  | cons a e ih =>
    obtain ⟨k, v⟩ := a
    by_cases hk : μ = k
    · subst hk; simp at h; simp [h]
    · rw [List.lookup_cons, show (μ == k) = false by simpa using hk] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem key_unique {e : Digests n} (he : ¬Collides e) {μ μ' y} (h : (μ, y) ∈ e) (h' : (μ', y) ∈ e) : μ = μ' := by
  have he : (e.map (·.2)).Nodup := Classical.not_not.1 he
  induction e with
  | nil => cases h
  | cons a e ih =>
    rw [List.map_cons, List.nodup_cons] at he
    have hm : ∀ {k}, (k, y) ∈ e → y ∈ e.map (·.2) := fun h => List.mem_map_of_mem (f := (·.2)) h
    rcases List.mem_cons.1 h with rfl | g <;> rcases List.mem_cons.1 h' with g' | g'
    · cases g'; rfl
    · exact (he.1 (hm g')).elim
    · subst g'; exact (he.1 (hm g)).elim
    · exact ih (fun h => h he.2) g g' he.2

theorem Collides.cons {e : Digests n} (h : Collides e) (a) : Collides (a :: e) :=
  fun h' => h (List.nodup_cons.1 h').2

theorem collides_dig {e : Digests n} (h : Collides e) (μ) : All (fun d => Collides d.2) (dig μ e) := by
  unfold dig; split
  · exact h
  · exact fun _ => h.cons _

theorem rel_dig {c : Cache S} {s : Digests n × Cache S} (h : Rel c s) (μ) :
    All (fun d => Collides d.2 ∨ (¬Collides d.2 ∧ Rel c (d.2, s.2) ∧ d.2.lookup μ = some d.1)) (dig μ s.1) := by
  refine All.mono (P := fun d => Collides d.2 ∨ (Rel c (d.2, s.2) ∧ d.2.lookup μ = some d.1)) ?_
    fun d hd => Classical.byCases .inl fun hc => .inr ⟨hc, hd.resolve_left hc⟩
  unfold dig; split
  · rename_i hy; exact .inr ⟨h, hy⟩
  · rename_i hy
    refine all_bind.2 (all_of_forall (fun y => ?_) _)
    by_cases hm : y ∈ s.1.map (·.2)
    · exact .inl fun hn => (List.nodup_cons.1 hn).1 hm
    · refine .inr ⟨⟨h.1, fun ι μ' ctr => ?_, fun ι y' ctr hy' => h.2.2 _ _ _ fun hh => hy' (List.mem_cons_of_mem _ hh)⟩,
        by simp⟩
      rw [h.2.1]
      by_cases e : μ' = μ
      · subst e; simp [hy, h.2.2 ι y ctr hm]
      · simp only [List.lookup_cons, show (μ' == μ) = false by simpa using e]

theorem Rel.agree {c : Cache S} {s : Digests n × Cache S} (h : Rel c s) {μ y} (hy : s.1.lookup μ = some y) :
    Agree μ (toBits y) c s.2 := ⟨h.1, fun ι ctr => by rw [h.2.1, hy]; rfl⟩

theorem Rel.cons {c c' d d' : Cache S} {e : Digests n} (h : Rel c (e, c')) (he : ¬Collides e) {ι μ ctr y a}
    (hy : e.lookup μ = some y) (hg : d.g = d'.g) (h1 : d.last = ((ι, μ, ctr), a) :: c.last)
    (h2 : d'.last = ((ι, toBits y, ctr), a) :: c'.last) : Rel d (e, d') := by
  refine ⟨hg, fun ι' μ' ctr' => ?_, fun ι' y' ctr' hy' => ?_⟩
  · simp only [h1, h2]
    by_cases eq : (ι', μ', ctr') = (ι, μ, ctr)
    · cases eq; simp [hy]
    · rw [List.lookup_cons, show ((ι', μ', ctr') == (ι, μ, ctr)) = false by simpa using eq, h.2.1]
      cases hy' : e.lookup μ' with
      | none => rfl
      | some y' =>
        have : ¬(ι', toBits y', ctr') = (ι, toBits y, ctr) := fun hh => by
          simp only [Prod.mk.injEq, toBits_inj] at hh
          obtain ⟨rfl, rfl, rfl⟩ := hh
          exact eq (by rw [key_unique he (mem_of_lookup hy) (mem_of_lookup hy')])
        simp only [Option.bind_some, List.lookup_cons,
          show ((ι', toBits y', ctr') == (ι, toBits y, ctr)) = false by simpa using this]
  · have : ¬(ι', toBits y', ctr') = (ι, toBits y, ctr) := fun hh => by
      simp only [Prod.mk.injEq, toBits_inj] at hh
      obtain ⟨rfl, rfl, rfl⟩ := hh
      exact hy' (List.mem_map_of_mem (f := (·.2)) (mem_of_lookup hy))
    simp only [h2, List.lookup_cons, show ((ι', toBits y', ctr') == (ι, toBits y, ctr)) = false by simpa using this]
    exact h.2.2 _ _ _ hy'

theorem collides_viaRom (f : S.Others) (q) (s : Digests n × Cache S) (h : Collides s.1) :
    All (fun r => Collides r.2.1) (viaRom f n q s) := by
  cases q with
  | other q => exact h
  | g j x => rw [viaRom_g]; exact all_bind.2 (all_of_forall (fun _ => h) _)
  | last ι μ ctr =>
    rw [viaRom_last]
    exact (collides_dig h μ).bind fun _ hd => all_bind.2 (all_of_forall (fun _ => hd) _)

theorem simLe_viaRom (f : S.Others) (q) {c} {s : Digests n × Cache S} (h : Rel c s) :
    SimLe (fun x y => x.1 = y.1 ∧ Rel x.2 y.2) (fun y => Collides y.2.1) (rom f q c) (viaRom f n q s) := by
  cases q with
  | other q => exact SimLe.pure ⟨rfl, h⟩
  | g j x =>
    rw [viaRom_g]
    refine simLe_map_right ((simLe_g f j x h.1).mono (fun a b ⟨h1, h2, h3, h4⟩ => .inl ⟨h1, h2, ?_⟩) fun _ h => h)
    simp only [h3, h4]; exact h.2
  | last ι μ ctr =>
    rw [viaRom_last]
    refine simLe_bind_right ((rel_dig h μ).mono fun d hd => ?_)
    rcases hd with hd | ⟨hn, hr, hy⟩
    · exact SimLe.of_bad _ (all_bind.2 (all_of_forall (fun _ => hd) _))
    · refine simLe_map_right ((simLe_last f ((hr.agree hy).2 ι ctr)).mono
        (fun a b ⟨h1, h2, h3, h4⟩ => .inl ⟨h1, ?_⟩) fun _ h => h)
      have hg : a.2.g = b.2.g := by rw [h2, h3, h.1]
      rcases h4 with ⟨h4, h5⟩ | ⟨y, h4, h5⟩
      · refine ⟨hg, ?_⟩
        simp only [h4, h5]; exact hr.2
      · exact hr.cons hn hy hg h4 h5

theorem simLe_rest (hS : S.IgnoresString) (f : S.Others) (A : Prog S.All (Bits × S.Signature)) (pk) :
    SimLe (fun a b => a.1 = b.1) (fun b => Collides b.2)
      ((run f A {}).bind fun r => run f (S.check pk r.1.1 r.1.2) r.2) (msgRest f n A pk) := by
  refine (SimLe.simulate (R := Rel) (bad := fun s => Collides s.1) (collides_viaRom f)
    (fun q _ _ h _ => simLe_viaRom f q h) A (s := {}) (t := ([], {}))
    ⟨rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩).bind (fun a b ⟨h1, h2⟩ => ?_) fun b hb =>
    (collides_dig hb _).bind fun _ hd => all_bind.2 (all_of_forall (fun _ => hd) _)
  refine simLe_bind_right ((rel_dig h2 b.1.1).mono fun d hd => ?_)
  rcases hd with hd | ⟨_, hr, hy⟩
  · exact SimLe.of_bad _ (all_bind.2 (all_of_forall (fun _ => hd) _))
  · rw [h1]
    exact simLe_map_right (simLe_check hS f pk _ (hr.agree hy))

/-! ## Collisions -/

theorem fresh_collides (e : Digests n) (μ) :
    avg (fun y => ind (Collides ((μ, y) :: e))) ≤ ind (Collides e) + e.length / 2 ^ n := by
  have h1 : avg (fun y => ind (Collides ((μ, y) :: e))) ≤ avg fun y => ind (Collides e ∨ y ∈ e.map (·.2)) :=
    avg_mono fun y => ind_mono fun h => Classical.byCases .inr fun hm =>
      .inl fun hn => h (List.nodup_cons.2 ⟨hm, hn⟩)
  have h2 := avg_ind_or_le (fun _ : BitVec n => Collides e) fun y => y ∈ e.map (·.2)
  have h3 := avg_ind_le_length (p := fun y => y ∈ e.map (·.2)) (e.map (·.2)) fun _ h => h
  simp only [avg_const, List.length_map, card_bitVec, Rat.natCast_pow, Rat.natCast_ofNat] at h2 h3
  grind

/-- A collision so far, and the bound for `q + 1` further messages. -/
noncomputable def potential (e : Digests n) (q : Nat) : Rat :=
  ind (Collides e) + ((q + 1) * e.length + (q + 1) * q / 2) / 2 ^ n

theorem collides_le (f : S.Others) (A : Prog S.All α) (m : α → Bits) {seen q} (hA : S.Strings A seen q)
    {s : Digests n × Cache S} (hs : ∀ μ, μ ∈ seen ↔ s.1.lookup μ ≠ none) :
    (A.simulate (viaRom f n) s).expect (fun r => (dig (m r.1) r.2.1).expect fun d => ind (Collides d.2)) ≤
      potential s.1 q := by
  have hp : (0 : Rat) ≤ (2 ^ n)⁻¹ := Rat.le_of_lt (Rat.inv_pos.2 (Rat.pow_pos (by decide)))
  induction A generalizing seen q s with
  | pure a =>
    have hl : (0 : Rat) ≤ s.1.length := Rat.natCast_nonneg
    have hq : (0 : Rat) ≤ q := Rat.natCast_nonneg
    have h1 := Rat.mul_nonneg hl hp
    have h2 := Rat.mul_nonneg hq h1
    have h3 := Rat.mul_nonneg hq hp
    have h4 := Rat.mul_nonneg hq h3
    have := fresh_collides s.1 (m a)
    simp only [simulate_pure, expect_pure, dig, potential, Rat.div_def] at this ⊢
    split
    · simp only [expect_pure]; grind
    · simp only [expect_bind, expect_pure, expect_bits]; grind
  | unif j k ih => simp only [simulate_unif, expect_unif]; exact avg_le fun i => ih i (hA i) hs
  | query x k ih =>
    simp only [simulate_query, expect_bind]
    cases x with
    | other x => exact ih _ (hA _) hs
    | g j x =>
      simp only [viaRom_g, expect_bind, expect_pure]
      exact expect_le _ fun r => ih r.1 (s := (s.1, r.2)) (hA _) hs
    | last ι μ ctr =>
      simp only [viaRom_last, expect_bind, expect_pure, dig]
      simp only [Strings] at hA
      split
      · rename_i y hy
        rw [ite_eq_left ((hs μ).2 (by simp [hy]))] at hA
        simp only [expect_pure]
        exact expect_le _ fun r => ih r.1 (s := (s.1, r.2)) (hA _) hs
      · rename_i hy
        rw [ite_eq_right fun h => (hs μ).1 h hy] at hA
        obtain ⟨t, rfl⟩ : ∃ t, q = t + 1 := ⟨q - 1, by omega⟩
        simp only [expect_bind, expect_pure, expect_bits]
        refine Rat.le_trans (avg_mono (g := fun y => potential ((μ, y) :: s.1) t) fun y =>
          expect_le _ fun r => ih r.1 (s := ((μ, y) :: s.1, r.2)) (hA.2 _) fun μ' => ?_) ?_
        · by_cases e : μ' = μ
          · simp [e]
          · simp only [List.mem_cons, e, false_or, hs, List.lookup_cons, show (μ' == μ) = false by simpa using e]
        · have := fresh_collides s.1 μ
          simp only [potential, avg_add, avg_const, List.length_cons, Rat.div_def] at this ⊢
          push_cast
          grind

theorem msgRest_collides (f : S.Others) {A : Prog S.All (Bits × S.Signature)} {q} (hA : S.Strings A [] q) (pk) :
    (msgRest f n A pk).expect (fun r => ind (Collides r.2)) ≤ (q + 1) * q / 2 / 2 ^ n := by
  have := collides_le (n := n) f A (·.1) hA (s := ([], {})) (by simp)
  simp only [msgRest, expect_bind, expect_pure, expect_const]
  simpa [potential, Collides, ind_false] using this

end Digest
open Digest

theorem stringsFromMessages : StringsFromMessages := by
  intro S n f hS B q hB
  rw [probROM_nmaGame, probMsgROM_msgForger, ← expect_const (ev f S.gen) ((q + 1) * q / 2 / 2 ^ n), ← expect_add]
  refine expect_mono _ fun g => ?_
  have h1 := (simLe_rest (n := n) hS f (B g.1) g.1).ind_le (P := fun r => r.1 = true)
    (Q := fun r => r.1 = true ∨ Collides r.2) (fun _ _ h h' => .inl (h ▸ h')) fun _ => .inr
  have h2 := expect_mono (msgRest f n (B g.1) g.1) fun r => ind_or_le (r.1 = true) (Collides r.2)
  have h3 := msgRest_collides (n := n) f (hB g.1) g.1
  rw [expect_add] at h2
  grind

end Selection.Single
