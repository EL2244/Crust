import MoulinMajority.Adaptive.Counted.Proof.Code.GameTab
/-! # The test of the caps in the last step -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.Code.Last
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {E : Library} {v : Val} {c c' c'' : Code} {m m' m'' β π : ℕ}

theorem ev_leads [Lends E G k β π] [Bad] {t : Task G} {j : Party G} (h : Ev E v t task c m) (h' : Ev E v j cnt c' m')
    (h'' : Ev E v G.corrupt flags c'' m'') :
    Ev E v (t.IsLeader j) (sized 2) (.comp (leads_made G).code (.pair (.pair c c') c'')) (m + m' + m'' + 2 ^ 19 + π + 3) :=
  (((h.two h'.party).two h'').comp fun _ ⟨_, _, e, ⟨_, _, e', p, p'⟩, p''⟩ =>
    e ▸ e' ▸ (leads_made G).spec k E β π t j _ _ _ (Sub.out _ _ p) p' p'').le (by omega)
/-- The runs of kind i at the least party that has not fallen. -/
def led [Bad] (l : List (PrepRun G)) (i : ℕ) : ℕ := l.countP fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = i
/-- The attempts opened at the least party that has not fallen. -/
def tries [Bad] (l : List (Party G × Task G × ℕ)) : ℕ := ((l.filter fun y => y.2.1.IsLeader y.1).map (·.2.2)).sum
theorem capped_iff (z : Stand G) : letI := Bad.of z.fallen; z.Capped ↔ led z.w.runs 0 ≤ G.maxKeys ∧ led z.w.runs 1 ≤ G.maxBatches ∧
    led z.w.runs 2 ≤ G.maxReshares ∧ tries z.opened.reverse ≤ G.maxAttempts := by
  simp only [Stand.Capped, tries, List.filter_reverse, List.map_reverse, List.sum_reverse, ← and_assoc]
  exact and_congr_left' ⟨fun h => ⟨⟨h (.keygen 0), h (.batch ∅ ⟨0, 0, 0, 0, 0⟩ 0)⟩, h (.reshare ∅ ⟨0, 0, 0, 0, 0⟩ 0)⟩,
    fun h t => by cases t; exacts [h.1.1, h.1.2, h.2]⟩

variable (G)
theorem ledAt_made : Made (2 ^ 12) fun c => ∀ k E β π [Lends E G k β π] [Bad] (l : List (PrepRun G)) i n wl wF (e : n < l.length),
    earlies β l wl → flags G.corrupt wF → i ≤ 2 → n < 2 ^ 300 → Ev E (pair (pair (pair wl wF) (num i)) (num n))
      (l[n].transcript.task.IsLeader l[n].party ∧ l[n].transcript.task.cap.1 = i) (sized 2) c (2 ^ 19 + 2 ^ 11 + π) := by
  apply Exists.intro; refine ⟨fun k E β π _ _ l i n wl wF e h hF hi hn => ?_, ?_⟩
  · have L : Ev E (pair (pair (pair wl wF) (num i)) (num n)) l (earlies β) (.comp .fst (.comp .fst .fst)) 5 := ⟨_, _, rfl, h, le_rfl⟩
    have A := (ev_earlyAt L (ev_snd (cnt_of hn))).comp (e' := l[n]) (r' := earlyRun β) fun _ g =>
      ev_snd'' (by rw [List.getElem?_eq_getElem e] at g; exact g.2)
    have F : Ev E (pair (pair (pair wl wF) (num i)) (num n)) G.corrupt flags (.comp .snd (.comp .fst .fst)) 5 := ⟨_, _, rfl, hF, le_rfl⟩
    have I : Ev E (pair (pair (pair wl wF) (num i)) (num n)) i (upto 2) (.comp .snd .fst) 3 := ⟨_, _, rfl, ⟨rfl, hi⟩, le_rfl⟩
    have P := ev_leads (t := l[n].transcript.task) (j := l[n].party) inferInstance inferInstance F
    exact Ev.want.le (by simp only [wd_eq, sizes]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem led_made : Made (2 ^ 13) fun c => ∀ k E β π [Lends E G k β π] [Bad] (l : List (PrepRun G)) i wl wF, earlies β l wl →
    flags G.corrupt wF → i ≤ 2 → l.length < 2 ^ 299 →
    Ev E (pair (pair wl wF) (num i)) (led l i) cnt c (l.length * (2 ^ 19 + 2 ^ 12 + π) + 20) := by
  apply Exists.intro; refine ⟨fun k E β π _ _ l i wl wF h hF hi hl => ?_, ?_⟩
  · have s : l.length.size ≤ 299 := Nat.size_le.2 hl
    have le (n : ℕ) : led (l.take n) i ≤ n := List.countP_le_length.trans (List.length_take_le ..)
    have L : Ev E (pair (pair wl wF) (num i)) l (earlies β) (.comp .fst .fst) 3 := ⟨_, _, rfl, h, le_rfl⟩
    refine (Ev.upToBy (N := l.length) (fun n s => s = num (led (l.take n) i)) (ev_count L (fun _ u => u.1) le_rfl) evEnd (fun _ u => u)
      (fun n e s u => (count_step ((ledAt_made G).spec k E β π l i n wl wF e h hF hi (by omega)) u (le n) e).as fun _ g => ?_) fun s u => ?_).le ?_
    · rw [g, List.take_add_one, List.getElem?_eq_getElem e]
      simp only [led, Option.toList_some, List.countP_append, List.countP_singleton, decide_eq_true_eq]; congr
    · rw [u, List.take_length]; exact cnt_of (List.countP_le_length.trans_lt (by omega))
    · have := Nat.mul_le_mul_left l.length (show 1 + (1 + (2 ^ 19 + 2 ^ 11 + π) + 1) + 1 + (wd l.length + 2) + 1 + 2 * l.length.size + 17 ≤
        2 ^ 19 + 2 ^ 12 + π by rw [wd_eq]; omega)
      omega
  · exact Sized.out.trans (by decide +kernel)
theorem triesAt_made : Made (2 ^ 12) fun c => ∀ k E β π [Lends E G k β π] [Bad] (y : Party G × Task G × ℕ) x wl wF s u, flags G.corrupt wF →
    sized 310 x s → opener y u → Ev E (pair (pair (pair wl wF) s) u) (x + if y.2.1.IsLeader y.1 then y.2.2 else 0) (fun x w => w = num x) c
      (2 ^ 19 + 2 ^ 10 + π) := by
  apply Exists.intro; refine ⟨fun k E β π _ _ y x wl wF s u hF g g' => ?_, ?_⟩
  · have S : Ev E (pair (pair (pair wl wF) s) u) x (sized 310) _ _ := Ev.soFar g
    have Y : Ev E (pair (pair (pair wl wF) s) u) y opener _ _ := ev_snd g'
    have F : Ev E (pair (pair (pair wl wF) s) u) G.corrupt flags (.comp .snd (.comp .fst .fst)) 5 := ⟨_, _, rfl, hF, le_rfl⟩
    have P := ev_leads (Y.comp fun _ p => (ev_snd'' p.2).comp fun _ p => ev_fst' p.1) (Y.comp fun _ p => ev_fst' p.1) F
    have N : Ev E _ y.2.2 (upto 32) _ _ := Y.comp fun _ p => (ev_snd'' p.2).comp fun _ p => ev_snd'' p.2
    exact ((Ev.wantCode (e := x + if y.2.1.IsLeader y.1 then y.2.2 else 0)).as fun _ p => p.1).le (by simp only [wd_eq, sizes]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem tries_made : Made (2 ^ 13) fun c => ∀ k E β π [Lends E G k β π] [Bad] (l : List (Party G × Task G × ℕ)) wl wF,
    many opener l.length l wl → flags G.corrupt wF → l.length < 2 ^ 299 →
    Ev E (pair wl wF) (tries l) (sized 310) c (l.length * (2 ^ 19 + 2 ^ 12 + π) + 20) := by
  apply Exists.intro; refine ⟨fun k E β π _ _ l wl wF h hF hl => ?_, ?_⟩
  · have s : l.length.size ≤ 299 := Nat.size_le.2 hl
    have fit {x n : ℕ} (e : x ≤ 32 * n) (e' : n ≤ l.length) : sized 310 x (num x) := ⟨rfl, size_le_of_lt (by omega)⟩
    refine (Ev.walk (fun d s => s = num (tries d) ∧ tries d ≤ 32 * d.length) (ev_fst' h) evEnd (fun _ u => ⟨u, le_rfl⟩)
      (fun d y t e u s g g' => ((triesAt_made G).spec k E β π y _ wl wF s u hF (g'.1 ▸ fit g'.2 (by simp [e])) g).as fun _ p => ?_)
      fun s u => u.1 ▸ fit u.2 le_rfl).le ?_
    · have := g.2.2.2
      by_cases c : y.2.1.IsLeader y.1 <;> simp [p, c, tries, List.filter_append] at g' ⊢ <;> omega
    · have := Nat.mul_le_mul_left l.length (show 2 ^ 19 + 2 ^ 10 + π + l.length.size + 23 ≤ 2 ^ 19 + 2 ^ 12 + π by omega)
      omega
  · exact Sized.out.trans (by decide +kernel)
theorem capped_made : Made (2 ^ 16) fun c => ∀ k E β π [Lends E G k β π] n (z : Stand G) wz, n < 2 ^ 299 → stand β n z wz →
    Ev E wz z.Capped (sized 2) c (2 ^ 13 + (z.w.runs.length + z.opened.length) * (2 ^ 21 + 3 * π)) := by
  apply Exists.intro; refine ⟨fun k E β π _ n z wz hn h => ?_, ?_⟩
  · letI := Bad.of z.fallen
    have Z := ev_id (E := E) h
    have F := world_flags (stand_world Z)
    have R : Ev E wz z.w.runs (earlies β) _ _ := have := stand_world Z; inferInstance
    have r := h.1.1.2.1; have o : z.opened.length ≤ n := by simpa using h.2.2.2.1
    have L (i : ℕ) (e : i ≤ 2) : Ev E wz (led z.w.runs i) cnt _ _ := ((R.two F).two (evTag i)).comp fun _ ⟨_, _, e₁, ⟨_, _, e₂, p, p'⟩, p''⟩ =>
      e₁ ▸ e₂ ▸ p'' ▸ (led_made G).spec k E β π z.w.runs i _ _ p p' e (by omega)
    have L₀ := L 0 (by omega); have L₁ := L 1 (by omega); have L₂ := L 2 (by omega)
    have O : Ev E wz z.opened.reverse (many opener z.opened.reverse.length) _ _ := Z.place 3 fun _ u => u.2.2.2.le le_rfl
    have T := use2 O F fun _ _ p p' => (tries_made G).spec k E β π z.opened.reverse _ _ p p' (by simp; omega)
    clear L
    refine (Ev.test inferInstance (capped_iff z).symm).le ?_
    simp only [sizes, List.length_reverse]; ring_nf; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.Last
