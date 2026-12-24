import MoulinHelped.Counted.Proof.Coordinator.HubLogSend
open Common Cost MoulinHelped.Approvals MoulinHelped.ByteBlame MoulinHelped.OnBytes
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Cheaters.Coordinator
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val MoulinHelped.Counted.Programs
open Cost.Data (code)
open MoulinHelped.OnBytes (Log passed)
open MoulinHelped.Counted.Programs.Safe (evIte exLe exIte exRet onAsk)
variable {G : Setup} {k : Kit G} {E : Library} {δ : ENNReal} {φ : Fees} {v w : Val} {c c' c'' : Code} {a b i j m m' m'' n β π : ℕ}
variable {s : Log G}

theorem evSaid {l : List (Party G × Bytes)} (h : Ev E v l (many (_root_.Cost.both seat (sized b)) n) c m) :
    Ev E v (fun j => (l.lookup j).getD []) (table (withDefault [] (sized b)))
      (_root_.Cost.walk (_root_.Cost.walk c (.num 0) (.pair .snd (.comp .snd .fst))) (.num 0) (ap .put (.comp .snd .fst) (.pair (.comp .fst .snd) (.pair (.num 1) (.comp .snd .snd)))))
      (m + n * (2 * n.size + 600) + 40) :=
  (Ev.walk (l := l.reverse) (x := ()) (s₀ := fun _ w => w = num 0) (m'' := 540)
    (fun d t => table (withDefault [] (sized b)) (fun j => (d.reverse.lookup j).getD []) t) inferInstance evEnd
    (fun _ e j => e ▸ (get_zero _).symm ▸ ⟨none, rfl, rfl⟩) (fun d ⟨y₁, y₂⟩ _ _ u t p q =>
      (table.put (f' := fun j => ((d ++ [(y₁, y₂)]).reverse.lookup j).getD []) (Ev.soFar q) (⟨_, 3, rfl, p.1, le_rfl⟩ : Ev E (pair (pair v t) u) y₁ seat (.comp .fst .snd) 3)
        (⟨_, 6, rfl, ⟨some y₂, ⟨rfl, p.2⟩, rfl⟩, le_rfl⟩ : Ev E (pair (pair v t) u) y₂ (withDefault [] (sized b)) (.pair (.num 1) (.comp .snd .snd)) 6) (by simp)
        fun j e => by simp [List.lookup_cons, beq_false_of_ne e])|>.as (e' := ()) (fun _ => id) |>.le (by omega))
    fun _ p => by simpa using p).le (by ring_nf; omega)
theorem record_of {x : KeyInfo} (h : x.runNo + x.keyNo + x.committee < 2 ^ 256) : record x (code x) := by
  have := size_le_of_lt (d := 256) (show x.runNo < _ by omega); have := size_le_of_lt (d := 256) (show x.keyNo < _ by omega)
  have := size_le_of_lt (d := 256) (show x.committee < _ by omega); have := size_T x.t; have : (code x.rho).size ≤ 258 := Small.out x.rho
  refine ⟨⟨rfl, ?_⟩, by omega, by omega⟩
  change (code x.runNo).size + ((code x.keyNo).size + ((code x.committee).size + ((code x.rho).size + (code x.t).size + 1) + 1) + 1) + 1 ≤ _; omega
theorem load_made (k : Kit G) : Made (2 ^ 9) fun g => ∀ E β π [Lends E G k β π] z b n (a : CorruptReply G) (s : Log G) ws, b ≤ β →
    (code a).size ≤ b → a.key.runNo + a.key.keyNo + a.key.committee < 2 ^ 256 → log k n s ws →
    Ev E (pair (code a) ws) (cutIn (a.up z) s) (act z b) g (2 ^ 8 + 2 ^ 11 * π) := by
  apply Exists.intro; refine ⟨fun E β π L z b n a s ws e h h' hs => ?_, ?_⟩
  · obtain ⟨h₀, g⟩ := le_pair h; obtain ⟨h₁, g⟩ := le_pair g; obtain ⟨-, g₃⟩ := le_pair g
    obtain ⟨h₃, g⟩ := le_pair g₃; obtain ⟨h₄, g⟩ := le_pair g; obtain ⟨h₅, g⟩ := le_pair g; obtain ⟨h₆, g⟩ := le_pair g
    obtain ⟨-, g⟩ := le_pair g; obtain ⟨h₈, g⟩ := le_pair g; obtain ⟨h₉, -⟩ := le_pair g
    have A : Ev E (pair (code a) ws) a.said (many (_root_.Cost.both seat (sized b)) b) (.comp .fst .fst) 3 := ⟨_, _, rfl,
      many_mono (fun x _ ⟨p, q⟩ => by subst p; exact ⟨⟨rfl, seat_size _⟩, rfl, (le_pair q).2⟩) (many_of_code _ h₀).1 (many_of_code _ h₀).1.1, le_rfl⟩
    have B : Ev E (pair (code a) ws) (a.mute.sort (· ≤ ·)) (many seat b) (.comp (placeCode 1) .fst) 5 :=
      ⟨_, _, rfl, many_seats (many_of_code _ h₁).1.1, le_rfl⟩
    have C : Ev E (pair (code a) ws) s.cut.toList asSet _ _ := (evCut (ev_snd hs)).as fun _ p x => (p x).trans (by simp)
    have D : Ev E (pair (code a) ws) () (same (code a).snd.snd) (.comp (.comp .snd .snd) .fst) 5 := ⟨_, _, rfl, rfl, le_rfl⟩
    refine (((evSaid A).two ((inferInstance : Ev E _ (a.mute.sort (· ≤ ·) ++ s.cut.toList) asSet _ _).two D)).as ?_).le ?_
    · rintro _ ⟨_, _, rfl, p, _, _, rfl, q, rfl⟩
      refine ⟨a.search, rfl, ⟨p, fun x => (q x).trans (by simp [cutIn, CorruptReply.up]), record_of h', ⟨rfl, h₃⟩, ⟨rfl, h₄⟩, ⟨rfl, h₅⟩, ⟨rfl, h₆⟩,
        ⟨rfl, Small.out a.signed⟩, ⟨rfl, h₈⟩, ⟨rfl, h₉⟩, ⟨rfl, Small.out a.short⟩, a.sum, rfl, rfl⟩, ?_⟩
      change (code a.committee).size + ((code a.name).size + _ + 1) + 1 ≤ b at g₃
      change (code a.committee).size + (code a.name).size ≤ b; omega
    · have := L.large
      have := Nat.mul_le_mul_left b (Nat.size_le.2 (show b < 2 ^ 257 by omega))
      ring_nf at *; omega
  · exact Sized.out.trans (by decide +kernel)
theorem evClear (h : Ev E v s (log k n) c m) : Ev E v { s with cut := ∅ } (log k n)
    (.comp (.pair .fst (.pair (placeCode 1) (.pair (placeCode 2) (.num 0)))) c) (m + 14) :=
  h.comp fun _ ⟨t, p, q⟩ => ⟨_, 13, rfl, ⟨t, ⟨p.1, p.2.1, p.2.2.1, asSet_zero (by simp)⟩, q⟩, le_rfl⟩

theorem restart_made (k : Kit G) : Made 100 fun g => ∀ E n (s : Log G) h y ws wh, n < 2 ^ 299 → log k n s ws → seat h wh →
    Ev E (pair ws wh) (s.after k (.inl (.restart h)) y) (log k n) g (2 ^ 10) := by
  apply Exists.intro; refine ⟨fun E n s h y ws wh e hs hh => ?_, ?_⟩
  · obtain ⟨stamp, p, q, q'⟩ := id hs
    have S : Ev E (pair ws wh) s (log k n) .fst 1 := evFst hs
    have h₀ := evLen S; have h₁ := evSeats S; have h₃ := evCut S
    refine (evLog (s := s.after k (.inl (.restart h)) y) (stamp := update stamp h s.parties.length) (fun i => ?_) (fun c => ?_) h₀ h₁
      (table.put (evPart 2 (u := ws) p.2.2.1 (evFst rfl)) (ev_snd hh) (h₀.as fun _ => uptoCnt (by omega)) (update_self ..)
        fun _ g => update_of_ne g ..) h₃).le (by omega)
    · by_cases g : i = h
      · simp [g, Log.after]
      · simpa [g, Log.after] using q i
    · simp only [Log.after, List.mem_append, List.mem_filter, List.mem_range, decide_eq_true_eq, q']
      cases g : s.parties[c]? with
      | none => simp
      | some i =>
        have := (List.getElem?_eq_some_iff.1 g).1
        by_cases g' : k.host i = h <;> simp [g', this]
  · exact Sized.out.trans (by decide +kernel)
def wordTag : OperatorCall G → ℕ | .key .. => 0 | .approve .. => 1 | .vouch .. => 2 | .withdraw .. => 3 | .reshare .. => 4 | .restart _ => 5
theorem word_made (k : Kit G) : Made 300 fun g => ∀ E β [Programs.Fair G] δ φ n l (s : Log G) (x : OperatorCall G) ws, n < 2 ^ 299 → log k n s ws →
    (code x).size ≤ β → _root_.Cost.Ex E δ (downPort G β φ) (pair ws (code x)) (OnBytes.passed k l (.inl x) s) (_root_.Cost.both (sized (α := Option Unit) 8) (log k n)) g
      (2 ^ 11 + β + φ.move) := by
  apply Exists.intro; refine ⟨fun E β _ δ φ n l s x ws e hs hx => ?_, ?_⟩
  · refine' exLe (onAsk (Safe.asked (J := downPort G β φ) (x := .inl x) (s := β + 3) (f := φ.move + 70)
      ((evTag 1).two (ev_snd (r := sized β) ⟨rfl, hx⟩)) ?a) fun y => exRet (ev_pair (ev_snd y.ok) (Ev.inRound ?b))) ?c
    case a =>
      rintro _ ⟨_, _, rfl, rfl, p⟩
      exact ⟨⟨_, rfl, ⟨rfl, p⟩, by simp [Val.fst, isOra]⟩, by have := p.2; simp only [Val.size, sizes]; omega, le_rfl⟩
    case b =>
      have T : Ev E (pair ws (code x)) (wordTag x) (sized 4) (.comp .fst .snd) 3 := ⟨num (wordTag x), _, by cases x <;> rfl,
        ⟨rfl, by cases x <;> (simp only [wordTag]; decide)⟩, le_rfl⟩
      refine (inferInstance : Ev E _ (wordTag x = 5) (sized 2) _ _).branch (fun _ => test_zero)
        (c' := .comp (restart_made k).code (.pair .fst (.comp .snd .snd))) (m' := 2 ^ 10 + 6) (fun g => ?_) fun g => evFst ?_
      · cases x <;> first | (cases g; done) | skip
        exact Ev.comp (e := ()) (r := same (pair ws (code _))) ⟨_, 5, rfl, rfl, le_rfl⟩
          (fun _ t => t ▸ (restart_made k).spec E n s _ y.a ws _ e hs ⟨rfl, seat_size _⟩) |>.le (by omega)
      · cases x <;> first | exact hs | exact absurd rfl g
    case c => simp only [sizes, wd_eq, show Nat.size 5 = 3 by decide]; omega
  · exact Sized.out.trans (by decide +kernel)

theorem pass_made (k : Kit G) : Made (2 ^ 11) fun g => ∀ E β π [Lends E G k β π] δ φ n (l : List ℕ) (s : Log G) (x : ByteMove G) wl ws,
    n < 2 ^ 299 → asSet l wl → log k n s ws → ¬ x.isOra → (code x).size ≤ β →
    _root_.Cost.Ex E δ (downPort G β φ) (pair (pair wl ws) (code x)) (OnBytes.passed k l (.inr x) s) (_root_.Cost.both (realReply x) (log k (n + 1))) g (2 ^ 13 + 8 * π + φ.move) := by
  apply Exists.intro; refine ⟨fun E β π L δ φ n l s x wl ws e hl hs o hx => ?_, ?_⟩
  · have := L.large.2.1
    have H : Ev E (pair (pair wl ws) (code x)) (Holds l x) (sized 2) _ _ :=
      (Ev.caseOption (r' := sized 2) (·.elim False (· ∈ l)) (numOf_made.spec G E _ β x hx) (ev_false id) fun z =>
        evMem (h := (⟨_, 5, rfl, hl, le_rfl⟩ : Ev E (pair (pair (pair wl ws) (code x)) z.w) l asSet (.comp .fst (.comp .fst .fst)) 5)) (h' := ev_snd z.ok)).test
        (by rw [holds_iff]; cases numOf x <;> simp)
    have K (d : x.Reply) (hd : realReply x d (num 0)) : _root_.Cost.Ex E δ (downPort G β φ) (pair (pair wl ws) (code x))
        (if Holds l x then .ret (d, s) else .ask (.inr x) fun y => .ret (y, s.after k (.inr x) y)) (_root_.Cost.both (realReply x) (log k (n + 1))) _ _ :=
      exIte H (fun _ => exRet (c := .pair (.num 0) (.comp .snd .fst)) (n := 5) ⟨_, _, rfl, ⟨hd, hs.mono (by omega)⟩, le_rfl⟩) fun _ =>
        onAsk (exMove o (ev_snd ⟨rfl, hx⟩)) fun y => exRet (ev_pair (ev_snd y.ok) (after_eq (k := k) s x y.a ▸
          use2 (⟨_, 5, rfl, hs, le_rfl⟩ : Ev E (pair (pair (pair wl ws) (code x)) y.w) s (log k n) (.comp .snd (.comp .fst .fst)) 5)
            (Ev.comp (e := ()) (r := same (pair (pair ws y.w) (code x))) (c := .pair (.pair (.comp .snd (.comp .fst .fst)) .snd) (.comp .snd .fst))
              ⟨_, 11, rfl, rfl, le_rfl⟩ fun _ g => g ▸ (grown_made k).spec E β n s x y.a ws y.w hs o hx y.ok)
            fun u w => (pushed_made k).spec E n _ _ u w e))
    refine' exLe (n := _) ?a ?b
    case a =>
      cases x
      case ora | fn => exact absurd rfl o
      case reply | abort | sign => exact K none ⟨rfl, by decide⟩
      all_goals exact Safe.exAs _ (if_neg id).symm (K none ⟨rfl, by decide⟩)
    case b => omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Cheaters.Coordinator
