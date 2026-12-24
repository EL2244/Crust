import MoulinHelped.Counted.Proof.Coordinator.HubBase
open Common Cost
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
variable {G : Setup} {k : Kit G} {X Y Z : Type} {E : Library} {v w u : Val} {c c' c'' : Code} {m m' m'' n j β π : ℕ} {b : Turn G} {l : Link G}

theorem evTagged {P : Prop} {y : Y} {r : _root_.Cost.Rep Y} (h : Ev E v () (same u) c m) (e : u.fst = num 0 ↔ ¬ P) (h' : P → Ev E v y r c' m')
    (h'' : ¬ P → Ev E v y r c'' m'') : Ev E v y r (.ite (.comp .fst c) c' c'') (m + 1 + 1 + max m' m'' + 1) :=
  (h.comp (e' := ()) (r' := same u.fst) (m' := 1) fun _ g => ⟨_, _, rfl, congrArg Val.fst g, le_rfl⟩).branch (by rintro _ rfl; exact e) h' h''
theorem evShut {y s r} (h : Ev E v (b, y, s, r) (_root_.Cost.both (turn β j) (_root_.Cost.both (maybe (found b.home)) (_root_.Cost.both flag (many dig 1)))) c m) :
    Ev E v (Entry.shut b y s r) (entry β j) (.pair (.num 0) c) (m + 3) := (h.tag 0 fun _ g => ⟨rfl, g⟩).le (by simp; omega)
theorem evOne {x : X} {r : _root_.Cost.Rep X} (h : Ev E v x r c m) : Ev E v [x] (many r 1) (.pair c (.num 0)) (m + 1 + 1) := inferInstance
theorem evNo : Ev E v false flag (.num 0) 1 := ⟨_, _, rfl, ⟨rfl, by decide⟩, le_rfl⟩
theorem loading_eq (rid : Bytes) (o : Option (Option ReadyBatch)) (c : At G) : Post.entry b rid .loading (.inr (o, l, c)) =
    o.join.elim (.shut b none false [rid]) fun p => .waves b rid l c b.n p false := by rcases o with _ | _ | _ <;> rfl
theorem evJoin {o : Option (Option X)} {r : _root_.Cost.Rep X} (h : Ev E v o (maybe (maybe r)) c m) :
    Ev E v o.join (maybe r) (onSome c (.num 0) .snd) (m + 12) := Ev.caseOption Option.join h evNone fun z => ev_snd z.ok
variable (k) in
theorem post_proved : Builds k 512 (fun β j (x : Turn G × Bytes × Post G × Ended G) =>
      _root_.Cost.both (turn β j) (_root_.Cost.both dig (_root_.Cost.both (post β x.1) (ended β x.1 x.2.2.1))) x)
    (fun x => x.2.2.1.entry x.1 x.2.1 x.2.2.2) (fun β j _ => entry β j) ⟨2 ^ 8, 0, 0, 0, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ j x w h => ?_, ?_⟩
  · obtain ⟨b, rid, o, y⟩ := x; dsimp only at h ⊢
    have : Has _ b w.fst := ⟨h.1⟩; have : Has _ rid w.snd.fst := ⟨h.2.1⟩; have : Has _ y w.snd.snd.snd := ⟨h.2.2.2⟩
    have := has_same w.snd.snd.fst
    apply Ev.le
    · apply evOpen 3; simp only [nest]
      refine' evTagged (P := o ≠ .loading) here (by have := h.2.2.1; cases o <;> simp_all [post] <;> split_ifs <;> simp) (fun e => ?a) fun e => ?b
      case a =>
        obtain ⟨l, c, n, p, s, t, rfl⟩ : ∃ l c n p s t, o = .wave l c n p s t := by cases o; exacts [absurd rfl e, ⟨_, _, _, _, _, _, rfl⟩]
        have W : ∀ u, Ev E (pair (pair w.fst (pair w.snd.fst (pair w.snd.snd.fst w.snd.snd.snd))) u) (l, c, n, p, s) (waving β b)
          (.comp (.comp .snd (placeCode 2)) .fst) 9 := fun _ => ⟨_, _, rfl, h.2.2.1.2, le_rfl⟩
        exact Ev.caseSum (Post.entry b rid (.wave l c n p s t)) (ev y) (fun z => evShut (ev_pair (ev b) (ev_pair (Ev.some (ev_snd z.ok))
          (ev_pair ((W _).comp (c' := .comp .snd (.comp .snd (.comp .snd .snd))) fun _ g => ⟨_, _, rfl, g.1.2.2.2.2, le_rfl⟩) (evOne (ev rid))))))
          fun z => (ev_pair (ev b) (ev_pair (ev rid) (W _))).tag 7 fun _ g => ⟨rfl, g⟩
      case b =>
        obtain rfl := not_not.1 e
        refine' Ev.caseSum (Post.entry b rid .loading) (ev y) (fun z => evShut (ev_pair (ev b) (ev_pair (Ev.some (ev_snd z.ok))
          (ev_pair evNo (evOne (ev rid)))))) fun z => ?g1
        case g1 =>
          obtain ⟨x, u, g, f⟩ := z
          have : Has _ x u := ⟨g⟩
          rw [show Post.entry b rid .loading (.inr x) = _ from loading_eq rid x.1 x.2.2]
          exact Ev.caseOption (·.elim _ fun p => Entry.waves b rid x.2.1 x.2.2 b.n p false) (evJoin (ev x.1))
            (evShut (ev_pair (ev b) (ev_pair evNone (ev_pair evNo (evOne (ev rid)))))) fun z =>
            Ev.tag 6 (ev_pair (ev b) (ev_pair (ev rid) (ev_pair (ev x.2.1 (r := trails β b)) (ev_pair (ev x.2.2) (ev_pair (ev b.n)
              (ev_pair (ev_snd z.ok) evNo)))))) fun _ q => ⟨rfl, q.1, q.2.1, q.2.2, f⟩
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Cheaters.Coordinator
