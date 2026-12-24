import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayEnds
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayRead
/-! # Reads of KEM secrets, and the PRF under them -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Relay
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell OnCells)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Adaptive.OnBytes.Code.Safe
open scoped ENNReal
variable {G : Setup} {α : Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' c₃ : Code} {b j p n m m' m'' m₃ β π D f : ℕ} {s : HiddenStore G}
variable {z : Seen G} {i : Bool} (k : Kit G)

theorem secret_eq (l : s.caps.length = s.cts.length) (n : ℕ) : s.secret n = (s.caps.zip s.cts)[n]?.elim [] (·.1.2) := by
  unfold HiddenStore.secret
  by_cases e : n < s.cts.length
  · simp [List.getElem?_eq_getElem (l ▸ e : n < s.caps.length), List.getElem?_eq_getElem (show n < (s.caps.zip s.cts).length by simp; omega)]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]; rfl
theorem ev_secret (h : Ev E v s (store β j p) c m) (h' : Ev E v n hid c' m') : Ev E v (s.secret n) (sized 520)
    (onSome (ap .get (getCode 7 c) c') (.num 1) (.comp .snd (.comp .fst .snd))) (m + m' + 630) := by
  rw [secret_eq (Ev.store h).1.lens.1]
  exact (Ev.caseOption (fun o : Option ((Party G × Bytes) × Party G × Bytes) => o.elim [] (·.1.2)) (inferInstance : Ev E v (s.caps.zip s.cts)[n]? _ _ _)
    (m' := 2) ⟨_, _, rfl, sized_pack.2 ⟨rfl, by simp⟩, le_rfl⟩ (m'' := 5) fun y => ⟨_, _, rfl, y.ok.1.2, le_rfl⟩).le (by omega)
theorem dec_made : Made 200 fun g => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] j p (s : HiddenStore G) h ct w u u', store β j p s w →
    seat h u → sized (2 ^ 14) ct u' → Ev E (pair (pair w u) u') (s.dec k h ct) secret g (2 ^ 16 + 2 * π) := by
  apply Exists.intro; refine ⟨fun E β π L j p s x ct w u u' h h' h'' => ?_, ?_⟩
  · have : Has _ s w := ⟨h⟩; have : Has _ x u := ⟨h'⟩; have : Has _ ct u' := ⟨h''⟩
    have D := ev_dec (E := E) (v := pair (pair w u) u') (y := (k.K.gen (s.seeds x)).2) (ct := ct)
      (ev_key (b := 2 ^ 17) Ev.want (L.short _).2) Ev.want
    exact (Ev.caseOption (fun o : Option ℕ => o.elim (Sum.inr (List.ofFn (k.K.dec (k.K.gen (s.seeds x)).2 ct))) Sum.inl)
      (inferInstance : Ev E _ (s.cts.idxOf? (x, ct)) _ _ _) (ev_open evCode) fun z => ev_hid (ev_snd z.ok)).le (by norm_num; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_decaps [Lends E G k β π] {h ct} (g : Ev E v s (store β j p) c m) (g' : Ev E v h seat c' m') (g'' : Ev E v ct (sized (2 ^ 14)) c'' m'') :
    Ev E v (s.dec k h ct) secret (.comp (dec_made k).code (.pair (.pair c c') c'')) (m + m' + 1 + m'' + 1 + (2 ^ 16 + 2 * π) + 1) :=
  ((g.two g').two g'').comp fun _ ⟨_, _, e, ⟨_, _, e', q, q'⟩, q''⟩ => e ▸ e' ▸ (dec_made k).spec E β π j p s h ct _ _ _ q q' q''
theorem dec_lt {h ct c} (e : s.dec k h ct = .inl c) : c < s.cts.length := by
  unfold HiddenStore.dec at e
  cases o : s.cts.idxOf? (h, ct) <;> rw [o] at e <;> cases e
  exact (List.idxOf?_eq_some_iff.1 o).1
/-- The key under which the PRF reads: the number while both ends stand, and else the bytes. -/
def opened (s : HiddenStore G) (e : ℕ ⊕ Bytes) : ℕ ⊕ Bytes := e.elim (fun c => if c ∈ s.shownKems then .inr (s.secret c) else .inl c) .inr
theorem opened_made : Made 200 fun g => ∀ (G : Setup) E β j p (s : HiddenStore G) e w u, store β j p s w → secret e u →
    Ev E (pair w u) (opened s e) secret g (2 ^ 11) := by
  apply Exists.intro; refine ⟨fun G E β j p s e w u h h' => ?_, ?_⟩
  · have : Has _ s w := ⟨h⟩
    exact (Ev.caseSum (opened s) (ev_snd h') (fun y => evIte inferInstance (fun _ => ev_open (ev_secret inferInstance (ev_snd y.ok)))
      fun _ => ev_hid (ev_snd y.ok)) fun y => ev_open (ev_snd y.ok)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem ex_kem {e : ℕ ⊕ Bytes} {y : Bytes} (h : Ev E v z sees c m) (h' : Ev E v z.s (store β j p) c' m') (h'' : Ev E v e secret c'' m'')
    (h₃ : Ev E v y (sized b) c₃ m₃) (l : b + 1200 ≤ D) : Cost.Ex E δ (near i D f) v (z.kem e y) (flow i)
      (.comp (prf_made i).code (.pair (.pair (.pair (.pair c (.num (0 : Fin 4))) (.comp opened_made.code (.pair c' c''))) (word (label "pair"))) c₃))
      (m + m' + m'' + m₃ + 26 * b + f + lay i + 2 ^ 20) :=
  exLe (ex_prf (o := 0) h ((h'.two h'').comp fun _ ⟨_, _, q, a, a'⟩ => q ▸ opened_made.spec G E β j p z.s e _ _ a a')
    ((Query.ev_label "pair" (by decide +kernel) v).as fun _ => sized_le (by decide)) h₃ l) (by omega)
theorem outside_made : Made 15000 (Light k (· matches .outside ..)) := by
  apply Exists.intro; refine ⟨fun E β π L δ f b j p x z v u w e hv h h' r => ?_, ?_⟩
  · cases x <;> cases e
    rename_i o ct y
    obtain ⟨u₂, u₃, rfl, h₂, h₃⟩ := hv
    have g : Big (big β) := by have := L.large; unfold Big big; omega
    have := g.1
    apply exLe
    · apply Ex.after (u := pair (pair (pair (pair u w) (code o)) u₂) u₃) (c' := .pair (.pair (.pair .snd (.comp (placeCode 1) .fst))
        (.comp (placeCode 2) .fst)) (.comp (placeCode 3) .fst)) (k := 25) (e := rfl)
      have : Has _ z u := ⟨h⟩; have : Has _ z.s w := ⟨h'⟩; have : Has _ o (code o) := ⟨seat_sized (E := E) o⟩
      have : Has _ ct u₂ := ⟨h₂⟩; have : Has (strings (big β) 8) y u₃ := ⟨h₃⟩
      simp only [direct, HiddenStore.answer, via_map, via_kem h.filled]
      apply exMap (r := front) (ex_kem (i := false) inferInstance inferInstance (ev_decaps k inferInstance inferInstance inferInstance)
        (ev_parts inferInstance g) (by omega))
      exact fun s => ev_both (ev_first (ev_snd s.ok)) (evAs z.s fun _ q => q.mono le_rfl (by omega) q.1.cap)
    · simp only [lay, Bool.false_eq_true, if_false]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Relay
