import Cost.Proof.StepOption
import Rime.Counted.Proof.Samplers.Stub
import Rime.Counted.Proof.Signing.Log
import Rime.Counted.Proof.Steering.Base
open Cost Rime.Masked
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace Rime.Counted.Signing
open Classical Finset Common Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog PK call sample unif each)
open Cost.Data (code)
open scoped ENNReal
open Rime.Counted.Steering (len)
variable {α β Q : Type} {R : Q → Type} {J : Port Q R} {δ : ℝ≥0∞} {x : Caps} {E : Library} {v w : Val} {c c' c'' d : Code}
  {a b j m m' m'' n : ℕ} {ρ : Row}

theorem wd_tries (h : ρ ∈ Rime.rows) : ρ.K.size ≤ 8 := Nat.size_le.2 (by have := (row_facts ρ h).2.2.2.1; omega)
theorem upK [h : Fact (ρ ∈ Rime.rows)] : Up E v ρ.K ρ.K (cst 8 ρ.K) 9 :=
  ⟨ev_cst le_rfl (by have := (row_facts ρ h.out).2.2.2.1; omega)⟩
def tryAt (h : ρ ∈ Rime.rows) (i : _root_.Cost.Held (sized (wd ρ.K) : _root_.Cost.Rep (Fin ρ.K))) : _root_.Cost.Held (sized 9 : _root_.Cost.Rep (Fin ρ.K)) :=
  ⟨i.a, i.w, sized_le (by have := wd_tries h; rw [wd_eq]; omega) i.ok⟩
instance (priority := 1100) exTries [H : Fact (ρ ∈ Rime.rows)] {f : Fin ρ.K → Prog Q R β} {r} {s : _root_.Cost.Held (sized 9 : _root_.Cost.Rep (Fin ρ.K)) → _root_.Cost.Rep β}
    [h : ∀ i : _root_.Cost.Held (sized 9 : _root_.Cost.Rep (Fin ρ.K)), _root_.Cost.Ex E δ J (pair v i.w) (f i.a) (s i) c n] [e : Const s r] :
    _root_.Cost.Ex E δ J v (each ρ.K f) (table r) (_root_.Cost.times (cst 8 ρ.K) (.num 0) (eachBody c)) (ρ.K * (n + 60) + 22) := by
  obtain rfl := e.out
  exact (Ex.each (hk := upK) (s := fun _ => r) (h := fun i => h (tryAt H.out i))).mono (fun _ _ => id)
    (by have := Nat.mul_le_mul_left ρ.K (show n + 4 * ρ.K.size + 28 ≤ n + 60 by have := wd_tries H.out; omega); omega)
theorem evTries [H : Fact (ρ ∈ Rime.rows)] {f : Fin ρ.K → β} {r}
    (h : ∀ i : _root_.Cost.Held (sized 9 : _root_.Cost.Rep (Fin ρ.K)), Ev E (pair v i.w) (f i.a) r c n) : Ev E v f (table r)
      (upToBy (cst 8 ρ.K) (.num 0) (ap .put .snd (.pair (.comp .snd .fst) (.comp c .fst)))) (ρ.K * (n + 60) + 20) :=
  (evTable (hn := upK) (s := fun _ => r) (h := fun i => h (tryAt H.out i))).le
    (by have := Nat.mul_le_mul_left ρ.K (show n + 2 * ρ.K.size + 11 + 2 * ρ.K.size + 17 ≤ n + 60 by have := wd_tries H.out; omega); omega)
theorem again_by {r : _root_.Cost.Rep β} (g : ℕ → ℕ) : ∀ (k i : ℕ) (f : Fin k → Prog Q R β) (s : Val), i + k ≤ 7 →
    (∀ j : Fin k, _root_.Cost.Ex E δ J (pair v (num (i + j))) (f j) r c (g (i + j))) →
    Sim δ J (fun y (z : Val × ℕ) e => (∀ j : Fin k, r (y j) (z.1.snd.get (num (i + j)).path)) ∧
      (∀ j < i, z.1.snd.get (num j).path = s.get (num j).path) ∧ z.2 + e ≤ ∑ j : Fin k, g (i + j) + k * 40 + 1)
      (each k f) (_root_.Cost.again (run E (_root_.Cost.round (eachBody c))) k (pair (pair v (num i)) s))
  | 0, i, f, s, _, _ => .ret ⟨fun j => j.elim0, fun _ _ => rfl, by simp⟩
  | k + 1, i, f, s, hk, h => by
    rw [_root_.Cost.again, run_eachBody]
    refine Sim.bind ((h 0).out.right' _) ?_
    rintro a _ g ⟨y, ⟨h1, h2⟩, rfl⟩
    change Sim _ _ _ _ (Prog.bind (if num 1 = num 0 then _ else _) _)
    rw [if_neg (by simp)]
    refine ((again_by _ k (i + 1) (fun j => f j.succ) (s.put (num i).path y.1) (by omega) fun j => by
      rw [Nat.add_right_comm]; exact h j.succ).maps _ _).mono ?_
    rintro _ _ g' ⟨a', z, ⟨h3, h4, h5⟩, rfl, rfl⟩
    have : i.size ≤ 3 := Nat.size_le.2 (by omega); have : (k + 1).size ≤ 3 := Nat.size_le.2 (by omega)
    refine ⟨fun j => ?_, fun j hj => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · change r a (z.1.snd.get (num i).path); rw [h4 i (by omega), get_put, if_pos rfl]; exact h1
      · have := h3 j; rwa [Nat.add_right_comm] at this
    · change z.1.snd.get _ = _; rw [h4 j (by omega), get_put, if_neg (by simp; omega)]
    · simp only [Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero, Nat.add_right_comm i 1, ← Nat.add_assoc] at *; omega
theorem Ex.eachBy {r : _root_.Cost.Rep β} {f : Fin n → Prog Q R β} {cn : Code} (g : ℕ → ℕ) (hn : Up E v n 5 cn 4)
    (h : ∀ j : Fin n, _root_.Cost.Ex E δ J (pair v (num j)) (f j) r c (g j)) :
    _root_.Cost.Ex E δ J v (each n f) (table r) (_root_.Cost.times cn (.num 0) (eachBody c)) (∑ j : Fin n, g j + 216) := by
  obtain ⟨_, k, g1, ⟨rfl, g2⟩, g3⟩ := hn.ev.out
  refine ⟨?_⟩
  simp only [run, g1]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (_root_.Cost.again (run E (_root_.Cost.round (eachBody c))) n (pair (pair v (num 0)) (num 0))) _) _)
  refine ((again_by (r := r) g n 0 f (num 0) (by omega) fun j => by rw [Nat.zero_add]; exact h j).right' _).right _ ?_
  rintro y _ _ ⟨z, ⟨h1, -, h2⟩, rfl⟩
  exact ⟨fun j => by have := h1 j; rwa [Nat.zero_add] at this, by simp only [Nat.size_zero, Nat.zero_add] at *; omega⟩
theorem Ex.members [H : Fact (n ≤ 5)] {T : Finset (Fin n)} {i : ∀ j, Decidable (j ∈ T)} {p q : Fin n → Prog Q R β} {r : _root_.Cost.Rep β} {cn : Code}
    (hn : Up E v n 5 cn 4) (h : ∀ j : _root_.Cost.Held (sized 4), Ev E (pair v j.w) (j.a ∈ T) (sized 2) c m)
    (h' : ∀ j : _root_.Cost.Held (sized 4), _root_.Cost.Ex E δ J (pair v j.w) (p j.a) r c' m') (h'' : ∀ j : _root_.Cost.Held (sized 4), _root_.Cost.Ex E δ J (pair v j.w) (q j.a) r c'' m'') :
    _root_.Cost.Ex E δ J v (each n fun j => if j ∈ T then p j else q j) (table r) (_root_.Cost.times cn (.num 0) (eachBody (.ite c c' c'')))
                  (#T * m' + 5 * (m + m'' + 1) + 216) := by
  refine (Ex.eachBy (fun j => (if ∃ e : j < n, ⟨j, e⟩ ∈ T then m' else 0) + (m + m'' + 1)) hn fun j => ?_).mono (fun _ _ => id) ?_
  · let z : _root_.Cost.Held (sized 4 : _root_.Cost.Rep (Fin n)) := ⟨j, num j, rfl, party_size j⟩
    refine ⟨Sim.test (h z) (fun _ _ u => ?_) fun _ _ u => ?_⟩
    · rw [if_pos u, if_pos ⟨j.2, u⟩]; exact (h' z).out.mono fun _ _ _ t => ⟨t.1, by have := t.2; simp only; omega⟩
    · rw [if_neg u]; exact (h'' z).out.mono fun _ _ _ t => ⟨t.1, by have := t.2; simp only; omega⟩
  · have := Nat.mul_le_mul_right (m + m'' + 1) H.out
    have e : ∑ j : Fin n, (if ∃ e : j.val < n, ⟨j, e⟩ ∈ T then m' else 0) = #T * m' := by simp
    rw [sum_add_distrib, e, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; omega

theorem field [Data α] {y : α} {z : β} {r r'} (h : Ev E v y r c m) [s : _root_.Cost.Sub r exact] (d : Code) (k : ℕ)
    (e : ∃ u, run E d (code y) = pure (u, k) ∧ r' z u) : Ev E v z r' (.comp d c) (m + k + 1) :=
  h.comp fun _ p => s.out _ _ p ▸ let ⟨u, e, g⟩ := e; ⟨u, k, e, g, le_rfl⟩
section
variable {G : Group x.G} {r} [h : Ev E v G r c m] [_root_.Cost.Sub r exact]
instance : Ev E v G.gid (sized 514) (.comp .fst c) (m + 1 + 1) := field h _ _ ⟨_, rfl, rfl, Small.out G.gid⟩
instance : Ev E v G.A exact (.comp (.comp .fst (.comp .snd .snd)) c) (m + 5 + 1) := field h _ _ ⟨_, rfl, rfl⟩
end
section
variable {s : Rime.Share x.G} [h : Ev E v s share c m]
instance : _root_.Cost.Sub (share (x := x)) exact := ⟨fun _ _ p => p.1⟩
instance [Fact (x.ρ ∈ Rime.rows)] : Ev E v s.i (sized 4) (.comp .fst c) (m + 1 + 1) := field h _ _ ⟨_, rfl, rfl, party_size (n := x.ρ.n) s.i⟩
instance : Ev E v s.E pieces (.comp (.comp .snd .snd) c) (m + 3 + 1) :=
  field h _ _ ⟨_, rfl, rfl, let ⟨_, _, _, p, _⟩ := h.out; p.2⟩
end
section
variable {y : Session x.ρ x.W} [h : Ev E v y content c m] [H : Fact (x.ρ ∈ Rime.rows)]
instance : Ev E v y.S (sized 6) (.comp .fst c) (m + 1 + 1) := field h _ _ ⟨_, rfl, rfl, Small.out (α := Sets _ _) y.S⟩
instance : Ev E v y.mu (len 64) (.comp (.comp .fst .snd) c) (m + 3 + 1) := field h _ _ ⟨_, rfl, rfl, let ⟨_, _, _, p, _⟩ := h.out; p.2⟩
instance : Ev E v y.ssid (sized 514) (.comp (.comp .fst (.comp .snd .snd)) c) (m + 5 + 1) := field h _ _ ⟨_, rfl, rfl, Small.out y.ssid⟩
theorem digs_size (f : Fin x.ρ.n → Dig) : (code f).size ≤ 2576 :=
  (size_list fun i => Small.out (f i)).trans (by have := (row_facts _ H.out).1; omega)
instance : Ev E v y.commits (sized 2576) (.comp (.comp .fst (.comp .snd (.comp .snd .snd))) c) (m + 7 + 1) :=
  field h _ _ ⟨_, rfl, rfl, digs_size y.commits⟩
instance : Ev E v y.sum wraps (.comp (.comp .snd (.comp .snd (.comp .snd .snd))) c) (m + 7 + 1) :=
  field h _ _ ⟨_, rfl, rfl, Small.out y.sum⟩
end
instance {S mu ct cms s r} [h : Ev E v (S, mu, ct, cms, s) r c m] [t : _root_.Cost.Sub r (both exact (both (len 64) (both exact (both exact exact))))] :
    Ev E v (⟨S, mu, ct, cms, s⟩ : Session x.ρ x.W) content
      (.comp (.pair .fst (.pair (.comp .fst .snd) (.pair (.comp .fst (.comp .snd .snd)) (.pair (.comp .fst (.comp .snd (.comp .snd .snd)))
        (.comp .snd (.comp .snd (.comp .snd .snd))))))) c) (m + 27 + 1) :=
  h.comp fun u p => let ⟨p₁, p₂, p₃, p₄, p₅⟩ := t.out _ _ p
    ⟨_, _, rfl, ⟨by rw [p₁, p₂.1, p₃, p₄, p₅]; rfl, p₂.2⟩, le_rfl⟩
section
variable {l : Masked.Link x.ρ x.W} [h : Ev E v l linked c m]
instance : Ev E v l.offer (maybe (sized 514)) (.comp .fst c) (m + 1 + 1) := h.comp fun _ p => ⟨_, _, rfl, p.1, le_rfl⟩
instance : Ev E v l.other token (.comp .snd c) (m + 1 + 1) := h.comp fun _ p => ⟨_, _, rfl, p.2, le_rfl⟩
instance {o t r} [h : Ev E v (o, t) r c m] [s : _root_.Cost.Sub r (both (maybe (sized 514)) token)] :
    Ev E v (⟨o, t⟩ : Masked.Link x.ρ x.W) linked c m := h.as (s.out _)
end

theorem fine.mono {l : List (Note x.G)} (h : fine a l w) (e : a ≤ b) : fine b l w := ⟨sized_le e h.1, h.2⟩
instance [e : Le a b] : _root_.Cost.Sub (fine (x := x) a) (fine b) := ⟨fun _ _ h => fine.mono h e.out⟩
instance (priority := 1200) : Ev E v ([] : List (Note x.G)) (fine 1) (.num 0) 1 := ⟨_, _, rfl, ⟨⟨rfl, le_rfl⟩, by simp⟩, le_rfl⟩
instance (priority := 1200) : Ev E v ([.offer] : List (Note x.G)) (fine 5) (.pair (.pair (.num 0) (.num 0)) (.num 0)) 5 :=
  ⟨_, _, rfl, ⟨⟨rfl, le_rfl⟩, by simp⟩, le_rfl⟩
instance (priority := 1200) : Ev E v ([.commit] : List (Note x.G)) (fine 6) (.pair (.pair (.num 1) (.num 0)) (.num 0)) 6 :=
  ⟨_, _, rfl, ⟨⟨rfl, by decide⟩, by simp⟩, by decide⟩
instance (priority := 1200) : Ev E v ([.offer, .commit] : List (Note x.G)) (fine 10)
    (.pair (.pair (.num 0) (.num 0)) (.pair (.pair (.num 1) (.num 0)) (.num 0))) 10 := ⟨_, _, rfl, ⟨⟨rfl, by decide⟩, by simp⟩, by decide⟩
instance (priority := 1200) {S ct y} [h : WantCode E v (S, ct, y) b c m] : Ev E v ([.bind S ct y] : List (Note x.G)) (fine (b + 6))
    (.pair (.pair (.num 2) c) (.num 0)) (m + 6) :=
  (((h.out.tag 2 (y := ()) (r' := fun _ u => ∃ t, u = pair (num 2) t ∧ sized b (S, ct, y) t) fun t p => ⟨t, rfl, p⟩).two (ev_num 0 1)).as
    fun _ ⟨_, _, e, ⟨_, e', p⟩, q⟩ => ⟨⟨by rw [e, e', p.1, q.1]; rfl, by
      have := p.2; rw [e, e', q.1]; simp only [Val.size, code, Nat.size_zero, show Nat.size 2 = 2 by decide]; omega⟩, by simp⟩).le
    (by rw [show Nat.size 2 = 2 by decide]; omega)
variable [H : Fact (x.ρ ∈ Rime.rows)] {p : Fin x.ρ.K → Option Pick}
theorem given_made (x : Caps) : Made 300 fun c => x.ρ ∈ Rime.rows → ∀ E (z : (Fin x.ρ.K → Option Pick) × (Fin x.ρ.K → Option (Vec 5 Fq))) w,
    both (table (maybe (coded Fine))) (table (maybe any)) z w →
    Ev E w (Share.given z.1 z.2) (many (both (sized 9) (len 832)) 244) c 92000 :=
  ⟨_, fun row E z w p => by
    have : Fact (x.ρ ∈ Rime.rows) := ⟨row⟩; have : Has _ z w := ⟨p⟩
    have K := (row_facts _ row).2.2.2.1
    have h1 := evTries (E := E) (v := w) (f := fun k => (z.2 k).bind fun _ => (z.1 k).map fun y => (k.val, y.point))
      (r := maybe (both (sized 9) (len 832))) fun i =>
        Ev.caseOption (·.bind fun _ => (z.1 i.a).map fun y => (i.a.val, y.point)) (r := any) Ev.want evNone fun o =>
          Ev.caseOption (·.map fun y => (i.a.val, y.point)) (r := coded Fine) Ev.want evNone fun y =>
            have : Ev E (pair (pair (pair w i.w) o.w) y.w) i.a.val (sized 9) (.comp .snd (.comp .fst .fst)) 5 := ⟨_, _, rfl, i.ok, le_rfl⟩
            (Ev.want : Ev E _ (some (i.a.val, y.a.point)) _ _ _)
    have h2 := h1.unload.as (e' := List.ofFn _) fun _ g => many_spine g K
    have h3 := h2.revKeep (f := id) fun o => ev_snd o.ok
    have h4 := h3.revAppend (evNil (k := 0))
    refine (h4.as fun _ q => ?_).le (by simp only [show Nat.size 244 = 8 by decide]; rw [max_eq_right (by decide), max_eq_right (by decide)]; omega)
    rwa [List.append_nil, List.reverse_reverse, List.ofFn_eq_map, List.filterMap_map] at q, Sized.out.trans (by decide +kernel)⟩
instance (priority := 1200) evGive {ct z r r'} [h : Ev E v ct (sized a) c m] [h' : Ev E v p (table (maybe (coded Fine))) c' m']
    [h'' : Ev E v z (table r) c'' m''] [s : AsMaybe r r'] : Ev E v ([.answer ct (Share.given p z)] : List (Note x.G)) (fine 1640000)
      (.pair (.pair (.num 3) (.pair c (.comp (walk (walk .id (.num 0) (.pair (atCell (.comp (.pair (.comp .id .fst) (.comp .id .snd)) .snd))
        (.comp .snd .fst))) (.num 0) (.pair .snd (.comp .snd .fst))) (.comp (given_made x).code (.pair c' c''))))) (.num 0))
      (m + m' + m'' + 120000) := by
  have a := (h'.two h'').comp fun _ ⟨_, _, e, q, q'⟩ => (given_made x).spec H.out E (p, z) _
    (e ▸ ⟨q, fun i => maybe_mono (fun _ _ _ => trivial) _ _ (s.out _ _ (q' i))⟩)
  obtain ⟨_, _, -, a', -⟩ := a.out
  refine ((((h.two a.encoded).tag 3 (y := ()) (r' := fun _ u => ∃ t, u = pair (num 3) t ∧ sized 1639990 (ct, Share.given p z) t)
    fun t ⟨_, _, e, q, q'⟩ => ⟨t, rfl, by rw [e, q.1, q'.1]; rfl, ?_⟩).two (ev_num 0 1)).as fun _ ⟨_, _, e, ⟨_, e', q⟩, q'⟩ =>
      ⟨⟨by rw [e, e', q.1, q'.1]; rfl, ?_⟩, by simp, ?_⟩).le (by
      simp only [show Nat.size 244 = 8 by decide, show Nat.size 3 = 2 by decide]; omega)
  · have := (dig_sized q).2; have := q'.2; rw [e]; simp only [Val.size]; omega
  · have := q.2; rw [e, e', q'.1]; simp only [Val.size, code, Nat.size_zero, show Nat.size 3 = 2 by decide]; omega
  · rintro _ _ g
    obtain ⟨rfl, rfl⟩ := Note.answer.inj (List.mem_singleton.1 g)
    refine ⟨(List.length_filterMap_le ..).trans (by simp), fun y g => ⟨?_, let ⟨_, t⟩ := many_mem a' y g; t.2.2⟩⟩
    obtain ⟨k, -, g⟩ := List.mem_filterMap.1 g
    obtain ⟨_, -, g⟩ := Option.bind_eq_some_iff.1 g; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 g; exact k.2
end Rime.Counted.Signing
