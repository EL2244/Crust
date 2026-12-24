import Refine.OutsideTables.Proof.Rules.Steps
import Refine.OutsideTables.Proof.Signer.Fit
/-! # The rules on items -/
noncomputable section
namespace Refine.OutsideTables.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open outside_tables.list (Lasting Attempt Step)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (signed residues chunk Chosen Try must drawn Sized)
open outside_tables.order (Order)
open outside_tables.signer (Signer Approval Held)
open Refine.Frazil (alter)
variable {s : Lasting} {m m' : Memory} {seen : List Bytes} {log : List Event}

theorem Inv.entry (I : Inv s.record.profile m seen log) {A b y} (h : m.entry s A b = some (y, m')) :
    Inv s.record.profile m' seen (log ++ match y with | .ok _ => event m m' b | .error _ => []) := by
  obtain ⟨d, f, -⟩ := entry_did I.fit h
  cases d with
  | refused e _ c => simpa using I.fewer f c
  | listed y o _ k st =>
    rw [show event m m' b = [.listed o.coin o.S o.mu o.items] by simp only [event, k, st.lists.1]; simp]; exact I.start st
  | idle y _ k c d =>
    have k : (b.getD 0 0).val ≠ 0 := fun q => k (Fin.ext q)
    rw [show event m m' b = [] by unfold event; rcases c with c | c <;> simp only [c, k] <;> simp, List.append_nil]; exact I.fewer f d
  | step y l o x o' k e el ex a lt len =>
    have k : (b.getD 0 0).val ≠ 0 := fun q => k (Fin.ext q)
    have told (c : (b.getD 0 0).val = 6) : (piece b 12 (toldBytes s.record.profile (b.getD 0 0).val)).getD 0 0 = b.getD 12 0 := by
      rw [c]; simp [piece, toldBytes, List.getD_eq_getElem?_getD]
    have ev m' : event m m' b = eventAt o (b.getD 11 0).val x ((piece b 12 (toldBytes s.record.profile (b.getD 0 0).val)).getD 0 0).val (b.getD 0 0).val := by
      simp only [event, if_neg k, e, ex, Option.toList_some, List.flatMap_singleton, eventAt]
      split <;> rename_i c <;> first | (rw [told c]; simp only [c]) | simp only [c]
    rw [ev]
    unfold stepped at f ⊢
    dsimp only at f ⊢
    split_ifs at f ⊢ with c7 c6
    · have J := I.acts el ex a (by omega)
      rw [close_all J.fit]
      exact J.fewer (fit_lists J.fit (List.eraseIdx_sublist ..)) (fewer_of (List.eraseIdx_sublist ..) (.refl _))
    · rw [told c6.1, c6.1, c6.2] at a ⊢
      cases a with
      | shows v => exact I.passed el ex v
      | close _ c => omega
    · exact I.acts el ex a fun c => c6 ⟨c.1, told c.1 ▸ c.2⟩
theorem Inv.entries {n} : ∀ {x : Pass} {b log e x'}, Inv s.record.profile x.memory seen log → entries s n x b = some (e, x') →
    Inv s.record.profile x'.memory seen (log ++ events s n x b) := by
  induction n with
  | zero => intro x b log e x' I h; cases b <;> cases h <;> simpa [events] using I
  | succ n ih =>
    intro x b log e x' I h
    cases b with
    | nil => cases h; simpa [events] using I
    | cons a b =>
      rw [entries_cons _ _ (by simp)] at h
      obtain ⟨⟨y, m⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
      have J := I.entry e
      rw [events, e]
      swap
      · simp
      cases y with
      | error _ => cases h; exact J
      | ok y => exact List.append_assoc .. ▸ ih (by rwa [after_memory]) h
theorem Inv.sweep (I : Inv s.record.profile m seen log) : Inv s.record.profile m.sweep seen log := I.fewer (fit_sweep I.fit) (fewer_sweep m)
theorem Inv.lists (I : Inv s.record.profile m seen log) {l} (h : l.Sublist m.lists) : Inv s.record.profile { m with lists := l } seen log :=
  I.fewer (fit_lists I.fit h) (fewer_of h (.refl _))
theorem Inv.sign (I : Inv s.record.profile m seen log) {A b y} (h : m.sign s A b = some y) :
    Inv s.record.profile y.2 seen (log ++ events s 256 ⟨[], m, A, none⟩ b) := by
  obtain ⟨⟨e, x⟩, q, rfl⟩ := Option.map_eq_some_iff.1 h
  have J := Inv.entries (x := ⟨[], m, A, none⟩) I q
  cases e with
  | none => exact J.sweep
  | some e =>
    refine Inv.sweep ?_
    split
    exacts [close_all J.fit _ ▸ J.lists (List.eraseIdx_sublist ..), J]
theorem lived (h : Lived s m seen log) : Inv s.record.profile m seen log := by
  induction h with
  | new => constructor <;> first | constructor <;> simp [coinsIn, kitsIn, attemptsIn] | simp
  | @salt m _ _ x d _ I => exact I.less (m' := { m with salt := x, newest := d }) ⟨I.fit.caps, I.fit.stock, I.fit.lists, I.fit.items⟩ (.refl _) (fun _ => id) I.known fun _ _ => id
  | join b y _ e I => exact I.less (fit_join I.fit e) (.refl _) (fun _ => id) I.known fun _ _ => id
  | drop _ I => exact I.less (fit_drop I.fit _) (.refl _) (fun _ => id) I.known fun _ _ => id
  | take b rid o h _ e t st n I =>
    refine I.less (fit_take I.fit e (takes_length t) st fun q => ?_) (.refl _) (fun _ => List.mem_cons_of_mem _)
      (List.forall_mem_append.2 ⟨fun y hy => List.mem_cons_of_mem _ (I.known y hy), by simp [st.names.1]⟩) fun x hx ⟨y, hy, a, c⟩ => ?_
    · exact let ⟨y, a, c⟩ := List.mem_map.1 q; n (c ▸ I.known y a)
    · refine ⟨y, (List.mem_append.1 hy).resolve_right fun q => n ?_, a, c⟩
      rwa [← st.names.1, ← List.mem_singleton.1 q, a]
  | sign A b y _ e I => exact I.sign e
  | withdraw keep _ I => exact I.lists List.filter_sublist
  | sweep _ I => exact I.sweep
  | discard _ I => exact I.fewer (fit_of I.fit (List.nil_sublist _) (List.nil_sublist _) nofun) (fewer_of (List.nil_sublist _) (List.nil_sublist _))

def asked (l : List Event) : List (ℕ × Bytes) := l.filterMap fun | .listed _ S μ _ => some (S, μ) | _ => none
theorem event_asked {b : Bytes} (k : b.getD 0 0 ≠ 0) : asked (event m m' b) = [] := by
  rw [event, if_neg (show (b.getD 0 0).val ≠ 0 from fun q => k (Fin.ext q)), asked, List.filterMap_eq_nil_iff]
  intro e he
  obtain ⟨o, -, he⟩ := List.mem_flatMap.1 he
  obtain ⟨x, -, he⟩ := List.mem_flatMap.1 he
  split at he <;> simp_all
theorem events_asked {n} : ∀ (x : Pass) (b), asked (events s n x b) = [] ∨
    ∃ a ∈ x.approval, a.record = s.record.«name» ∧ asked (events s n x b) = [(a.signers.val, bytes a.mu.val)] := by
  induction n with
  | zero => intro x b; cases b <;> exact .inl rfl
  | succ n ih =>
    intro x b
    cases b with
    | nil => exact .inl rfl
    | cons c b =>
      rw [events]
      swap
      · simp
      split
      swap
      · exact .inl rfl
      rename_i y m e
      have next := ih (x.after (c :: b) y.2 m) ((c :: b).drop y.1)
      rw [asked, List.filterMap_append, ← asked, ← asked]
      by_cases k : (c :: b).getD 0 0 = 0
      · rw [Pass.after, if_pos k] at next ⊢
        simp only [Memory.entry, k, Fin.val_zero, if_true] at e
        obtain ⟨r, er, e⟩ := Option.map_eq_some_iff.1 e
        rcases r with _ | r <;> cases e
        obtain ⟨o, e1, a, ea, e2, e3, e4⟩ := start_approved er
        rw [next.resolve_right (by simp)]
        exact .inr ⟨a, ea, e2, by simp only [event, k, e1]; simp [asked, e3, e4]⟩
      · rw [Pass.after, if_neg k] at next ⊢
        rwa [event_asked k, List.nil_append]

end Refine.OutsideTables.Proof.Sign
namespace Refine.OutsideTables.Proof
open Sign

theorem oneUse_holds : OneUse := fun _ _ _ _ _ h =>
  have I := lived h
  ⟨I.fit, I.once.1, I.once.2.1, I.once.2.2, fun a c c' u v => ⟨(I.responded a c u).2.2.1 c' v, (I.responded a c u).1⟩,
    fun b e a q => by have := I.order b e a q; cases e <;> exact this⟩
theorem approves_holds : Approves := fun _ m A b => events_asked ⟨[], m, A, none⟩ b

end Refine.OutsideTables.Proof
