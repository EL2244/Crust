-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.GameKey`.
import MoulinHelped.Adaptive.Counted.Proof.Code.GameLists
import MoulinHelped.Adaptive.Counted.Proof.Code.SeatPack
import MoulinHelped.Adaptive.Static.Proof.Packed.UpAfter
import MoulinHelped.Adaptive.Static.Proof.Soundness.StayWalk
open Cost MoulinMajority
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {α γ : Type} {β π : ℕ} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n : ℕ}

theorem spine_of {key : α → Val} : ∀ {l : List α} {w}, many (asKey key b) n l w → w = spine (l.map key) ∧ w.size ≤ l.length * (b + 1) + 1
  | [], _, h => by rw [many_nil.1 h]; exact ⟨rfl, by simp [Val.size]⟩
  | x :: l, _, h => by
    obtain ⟨u, t, rfl, ⟨rfl, g⟩, g'⟩ := h.split; obtain ⟨rfl, e⟩ := spine_of g'
    exact ⟨rfl, by simp only [Val.size, List.length_cons, Nat.succ_mul]; omega⟩
theorem many_mem {r : _root_.Cost.Rep α} : ∀ {l : List α} {w}, many r n l w → ∀ x ∈ l, ∃ u, r x u
  | y :: l, _, h, x, e => by
    obtain ⟨u, t, -, g, g'⟩ := h.split
    rcases List.mem_cons.1 e with rfl | e
    exacts [⟨u, g⟩, many_mem g' x e]
theorem spine_size {key : α → Val} : ∀ {l : List α}, (∀ x ∈ l, (key x).size ≤ b) → (spine (l.map key)).size ≤ l.length * (b + 1) + 1
  | [], _ => by simp [spine, Val.size]
  | x :: l, h => by
    have := spine_size (l := l) fun y e => h y (by simp [e]); have := h x (by simp)
    change (key x).size + (spine (l.map key)).size + 1 ≤ _; rw [List.length_cons, Nat.add_mul]; omega

section
variable [i : Fair G] {d : Transcript G} {r : Broadcast G}
omit i in
theorem digest.fine (h : digest β d w) : Fine d := fun r e => let ⟨u, g⟩ := many_mem h.2.1 r e; ⟨β, u, g⟩
theorem ckey_size (h : common β r w) : (ckey r).size ≤ 236 * 2 ^ 30 + 2 * β :=
  (((ckey_made G).spec i).2 ⟨fun _ _ => pure w, fun _ _ => .ret w, fun _ _ => 0, fun _ => 0⟩ β r w h).fact fun _ u => u.1 ▸ u.2
theorem dkey_inj {d' : Transcript G} (h : Fine d) (h' : Fine d') (e : dkey d' = dkey d) : d' = d := by
  obtain ⟨t, l⟩ := d; obtain ⟨t', l'⟩ := d'
  obtain rfl := Inj.out (Val.pair.inj e).1
  have g := spine_inj (Val.pair.inj e).2
  congr 1
  refine List.ext_getElem (by simpa using congrArg List.length g) fun j e₁ e₂ => ?_
  obtain ⟨_, _, p⟩ := h' _ (List.getElem_mem e₁); obtain ⟨_, _, p'⟩ := h _ (List.getElem_mem e₂)
  exact ((ckey_made G).spec i).1 _ _ _ _ _ _ p p' (by
    have := List.getElem_of_eq g (i := j) (by simpa using e₁); rwa [List.getElem_map, List.getElem_map] at this)
theorem digest.key (h : digest β d w) : asKey dkey (keyBits β) d (place 2 w) := by
  refine ⟨h.2.2, ?_⟩
  have e := spine_size (key := ckey) (l := d.past) fun r e => let ⟨_, g⟩ := many_mem h.2.1 r e; ckey_size g
  have := Nat.mul_le_mul_right (236 * 2 ^ 30 + 2 * β + 1) h.2.1.1; have := h.1.1.2; rw [h.1.1.1] at this
  rw [h.2.2, dkey, keyBits]; simp only [Val.size]; omega
theorem ev_dkey (h : Ev E v d (digest β) c m) : Ev E v d (asKey dkey (keyBits β)) (.comp (placeCode 2) c) (m + 6) :=
  h.place 2 fun _ => digest.key
omit i in
theorem ev_digest0 {t : Task G} (h : Ev E v t task c m) :
    Ev E v (⟨t, []⟩ : Transcript G) (digest β) (.comp (three .id (.num 0) (.pair .id (.num 0))) c) (m + 10) :=
  h.comp fun _ u => ⟨_, _, rfl, ⟨u, many_nil.2 rfl, by rw [u.1.1]; rfl⟩, le_rfl⟩
end
theorem longer_made (G : Setup) : Made (2 ^ 15) fun c => ∀ E [Fair G] β (d : Transcript G) r wd wr, digest β d wd → common β r wr →
    d.past.length < 44 → Ev E (pair wd wr) (⟨d.task, r :: d.past⟩ : Transcript G) (digest β) c (2 ^ 41 + 64) :=
  ⟨three (.comp (placeCode 0) .fst) (.pair .snd (.comp (placeCode 1) .fst)) (.pair (.comp (placeCode 0) .fst)
      (.pair (.comp (ckey_made G).code .snd) (.comp .snd (.comp (placeCode 2) .fst)))), fun E i β d r wd wr h h' e => by
    have h₀ : Ev E (pair wd wr) () (same (place 0 wd)) (.comp (placeCode 0) .fst) 3 := ⟨_, _, rfl, rfl, le_rfl⟩
    have h₁ : Ev E (pair wd wr) () (same (pair wr (place 1 wd))) (.pair .snd (.comp (placeCode 1) .fst)) 7 := ⟨_, _, rfl, rfl, le_rfl⟩
    have h₂ : Ev E (pair wd wr) () (same (place 2 wd).snd) (.comp .snd (.comp (placeCode 2) .fst)) 9 := ⟨_, _, rfl, rfl, le_rfl⟩
    refine ((ev_three h₀ h₁ (h₀.two (((ev_snd h').comp (((ckey_made G).spec i).2 E β r)).two h₂))).as ?_).le (by omega)
    rintro _ ⟨_, _, _, rfl, rfl, rfl, _, _, rfl, rfl, _, _, rfl, ⟨rfl, -⟩, rfl⟩
    exact ⟨h.1, (many.cons h' h.2.1).le e, by show pair _ (pair _ _) = _; rw [h.2.2, h.1.1.1]; rfl⟩,
  Sized.out.trans (by decide +kernel)⟩
def spliced (l : List α) (x : α) : List α := (l.reverse.take 3 ++ x :: l.reverse.drop 5).reverse
theorem spliced_made : Made (2 ^ 11) fun c => ∀ (α : Type) (r : _root_.Cost.Rep α) E (z : Held (_root_.Cost.both (many r 128) r)),
    Ev E z.w (spliced z.a.1 z.a.2) (many r 257) c (2 ^ 17) :=
  ⟨_, fun α r E z => by
    have A := (inferInstance : Ev E z.w z.a.1.reverse (many r 128) _ _).firsts (i := 3) Ev.wantCode (by decide) (by decide)
    have B : Ev E z.w (z.a.2 :: z.a.1.reverse.drop 5) (many r 129) _ _ := ((inferInstance : Ev E z.w z.a.2 r _ _).two
      (inferInstance : Ev E z.w (z.a.1.reverse.drop 5) (many r 128) _ _)).as fun _ ⟨_, _, e, p, q⟩ => e ▸ many.cons p q
    unfold spliced
    generalize z.a.1.reverse.take 3 = x at A; generalize z.a.2 :: z.a.1.reverse.drop 5 = y at B
    exact ((inferInstance : Ev E z.w (x ++ y).reverse (many _ _) _ _).as fun _ q => by simpa using q).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem spliced_length (l : List α) (x : α) : (spliced l x).length ≤ max 4 l.length := by simp [spliced]; omega
theorem many_keys {key : α → Val} : ∀ {l : List α}, (∀ x ∈ l, (key x).size ≤ b) → many (asKey key b) l.length l (spine (l.map key))
  | [], _ => many_nil.2 rfl
  | x :: l, h => many.cons ⟨rfl, h x (by simp)⟩ (many_keys fun y e => h y (by simp [e]))
theorem locked_made (k : Kit G) : Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] (d : Transcript G) w, digest β d w →
    Ev E w d.afterCommit (digest β) c (2 ^ 41 + 2 ^ 29 + 133 * π) :=
  ⟨_, fun E β π L d w h => by
    have : Has (digest β) d w := ⟨h⟩
    refine' ((Ev.want (e := d.task.slots = 0) (r := sized 2)).branch (fun _ => test_zero)
      (fun e => (ev_id h).as fun _ q => by rwa [Transcript.afterCommit, if_pos e]) fun e => ?a).le ?b
    case a =>
      have R : Ev E w (d.reply 7) (common β) _ _ := use2 (ev_id h) (⟨_, _, rfl, ⟨rfl, by decide⟩, le_rfl⟩ : Ev E w 7 (upto 128) (.num 7) 4)
        fun _ _ => (reply_made G).spec E β d 7 _ _ (lends_low L (by decide))
      have P : Ev E w d.past (many (common β) 128) _ _ := ev d.past
      have K : Ev E w d.past (many (asKey ckey (236 * 2 ^ 30 + 2 * β)) 128) (.comp .snd (placeCode 2)) 7 := ⟨_, _, rfl, by
        change many _ _ _ (place 2 w).snd; rw [h.2.2]
        exact (many_keys fun r e => let ⟨_, g⟩ := many_mem h.2.1 r e; ckey_size g).le (h.2.1.1.trans (by decide)), le_rfl⟩
      have l := (spliced_length d.past (d.reply 7)).trans (max_le (by decide) h.2.1.1)
      rw [show d.afterCommit = ⟨d.task.afterCommit, spliced d.past (d.reply 7)⟩ by rw [Transcript.afterCommit, if_neg e]; rfl]
      refine (Ev.want (e := d.task.afterCommit) (r := task)).keep fun u p => (ev_three (ev_snd p)
        (call2 (f := spliced) (spliced_made.spec _ (common β) E) P R).inRound ((ev_snd p).two (call2 (f := spliced)
          (spliced_made.spec _ (asKey ckey (236 * 2 ^ 30 + 2 * β)) E) K (R.comp (((ckey_made G).spec inferInstance).2 E β _))).inRound)).as ?_
      rintro _ ⟨_, _, _, rfl, p₀, p₁, _, _, rfl, p₂, p₃⟩
      exact ⟨p₀, p₁.le l, by rw [dkey, ← (spine_of p₃).1, ← p₂.1.1]; rfl⟩
    case b => exact Lin.le π (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem after_short (d : Transcript G) : d.afterCommit.past.length ≤ max 4 d.past.length := by
  unfold Transcript.afterCommit; split_ifs; exacts [le_max_right .., spliced_length d.past _]
theorem after_task (d : Transcript G) : d.afterCommit.task = d.task.afterCommit := by unfold Transcript.afterCommit; split_ifs with e; exacts [(after_zero e).symm, rfl]

theorem rkey_inj {I I' : SessionId G} (h : Seated I) (h' : Seated I') (e : rkey I' = rkey I) : I' = I := rkey_one h' h e
theorem nonce_key {x : ℕ ⊕ ℕ} (h : nonce x w) : asKey ncode (2 ^ 21 + 1) x w := by
  cases x with
  | inl i => exact ⟨h.1, by have := Nat.size_le.2 h.2; rw [h.1]; simp only [Val.size, Nat.size_one]; omega⟩
  | inr i => exact ⟨h.1, by have := h.2; rw [h.1]; simp only [Val.size]; omega⟩
theorem ev_nonce {r : Broadcast G} {j : Party G} (h : Ev E v r (common β) c m) (h' : Ev E v j (sized b) c' m') :
    Ev E v (r.nonces j) nonce (ap .get (.comp .snd (.comp (placeCode 3) c)) c') (m + m' + 2 * b + 12) :=
  (table.get (f := r.nonces) ((h.place (y := r.nonces) (r' := sparse (.inr 0) nonce) 3 fun _ ⟨_, _, _, _, _, _, _, _, _, e, u⟩ => e ▸ u.2.2.2.1).comp
    fun _ ⟨_, _, u⟩ => ⟨_, 1, rfl, u.2.1, le_rfl⟩) h').le (by omega)
def ridOn (t : Task G) (r : Broadcast G) : SessionId G := (t, fun j => if j ∈ t.parties ∪ t.receivers then some (r.nonces j) else none, r.sid)
theorem rid_made (k : Kit G) : Made (2 ^ 12) fun c => ∀ E β π [Lends E G k β π] (d : Transcript G) w, digest β d w →
    Ev E w d.sid (maybe rid) c (2 ^ 18 + 2 * π) :=
  ⟨_, fun E β π _ d w h => by
    have : Has (digest β) d w := ⟨h⟩
    rw [Transcript.sid, ← List.head?_reverse]
    refine' (Ev.caseOption (r := common β) (fun o => o.map (ridOn d.task)) Ev.want evNone fun z => ?a).le ?b
    case a =>
      have g : Ev E (pair w z.w) ((seats d.task).map z.a.nonces).reverse (many (asKey ncode (2 ^ 21 + 1)) 256) _ _ :=
        Ev.revMap inferInstance fun j => (ev_nonce (β := β) Ev.want Ev.wantCode).as fun _ => nonce_key
      have g' : Ev E (pair w z.w) ((seats d.task).map z.a.nonces).reverse.reverse _ _ _ := inferInstance
      have g₀ : Ev E (pair w z.w) d.task task _ _ := Ev.want
      have g₁ : Ev E (pair w z.w) z.a.sid (fun x u => u = code x) _ _ :=
        (ev_snd z.ok).place 4 fun _ ⟨_, _, _, _, _, _, _, _, _, e, u⟩ => e ▸ u.2.2.2.2.1
      refine (g₀.two (g₁.two g')).tag 1 ?_
      rintro _ ⟨u, _, rfl, p, _, u', rfl, rfl, p'⟩
      obtain ⟨rfl, e⟩ := spine_of p'
      refine ⟨rfl, fun j => by simp [ridOn, mem_seats], ⟨?_, ?_⟩, p⟩
      · simp only [Val.snd, rkey, ridOn, p.1.1, List.reverse_reverse, List.map_map]
        congr 3; exact List.map_congr_left fun j e => by rw [if_pos (mem_seats.1 e)]; rfl
      · have := Nat.mul_le_mul_right (2 ^ 21 + 1 + 1) p'.1; have := p.1.2; have := Small.out (α := Dig) z.a.sid
        simp only [Val.snd, Val.size] at *; omega
    case b => simp only [sizes]; omega, Sized.out.trans (by decide +kernel)⟩
instance [Lends E G k β π] {d : Transcript G} [h : Ev E v d (digest β) c m] :
    Ev E v d.sid (maybe rid) (.comp (rid_made k).code c) (m + (2 ^ 18 + 2 * π) + 1) := h.comp ((rid_made k).spec E β π d)

theorem ev_tagsAt [Fair G] {l : List (Tag G)} {d : Transcript G} (h : Ev E v l (tagged β) c m) (h' : Ev E v d (digest β) c' m') :
    Ev E v (tagParts l d) (tagsAt d) (ap .get (.comp .fst c) (.comp (placeCode 2) c')) (m + m' + 2 * keyBits β + 10) :=
  (keyedBy.get (f := tagParts l) (h.place 0 fun _ u => u.1) (ev_dkey h') (h'.fact fun _ => digest.fine)).le (by omega)
theorem ekey_inj {x y : Party G × Party G × Vals} (h : Brief x.2.2) (h' : Brief y.2.2) (e : ekey x = ekey y) : x = y :=
  Prod.ext (Inj.out (Val.pair.inj e).1) (Prod.ext (Inj.out (Val.pair.inj (Val.pair.inj e).2).1)
    ((exact_inj ⟨rfl, h⟩ ⟨rfl, h'⟩).1 (Val.pair.inj (Val.pair.inj e).2).2))
theorem ev_ekey [Fair G] {i j : Party G} {x : Vals} (h : Ev E v i (sized a) c m) (h' : Ev E v j (sized b) c' m') (h'' : Ev E v x vals c'' m'') :
    Ev E v (i, j, x) (asKey ekey (2 ^ 31)) (.pair c (.pair c' (.comp exact_made.code c''))) (m + m' + m'' + 2 ^ 30 + 3) :=
  ((h.two (h'.two h''.exact)).as (by
    rintro _ ⟨_, _, rfl, ⟨rfl, -⟩, _, _, rfl, ⟨rfl, -⟩, p⟩
    have := Narrow'.out _ _ p; have := seat_size i; have := seat_size j
    exact ⟨by rw [p.1]; rfl, by simp only [Val.size]; omega⟩)).le (by omega)
theorem ev_entry {e : Party G → Vals} {j : Party G} (h : Ev E v e (mostly vals) c m) (h' : Ev E v j (sized b) c' m') :
    Ev E v (e j) vals (.comp (.ite .snd (.comp .snd .snd) .fst) (.pair (.comp .fst c) (ap .get (.comp .snd c) c')))
      (2 * m + m' + 2 * b + 14) := by
  obtain ⟨u, i, h1, h2, h3⟩ := h.out
  have g : Ev E v () (same u) c m := ⟨u, i, h1, rfl, h3⟩
  have g₁ : Ev E v () (same u.fst) (.comp .fst c) _ := g.comp fun _ e => ⟨_, 1, rfl, by rw [e]; rfl, le_rfl⟩
  have g₂ : Ev E v () (same u.snd) (.comp .snd c) _ := g.comp fun _ e => ⟨_, 1, rfl, by rw [e]; rfl, le_rfl⟩
  have g₃ : Ev E v () (same (u.snd.get (code j).path)) (ap .get (.comp .snd c) c') _ :=
    g₂.op .get h' fun _ _ e e' => ⟨by rw [e, e'.1]; rfl, Nat.mul_le_mul_left 2 e'.2⟩
  refine ((g₁.two g₃).comp (m' := 5) ?_).le (by omega)
  rintro _ ⟨_, _, rfl, rfl, rfl⟩
  have := h2.2 j; dsimp only at this
  by_cases e : u.snd.get (code j).path = num 0
  · rw [e]; exact ⟨_, _, run_else rfl rfl, by rw [e, if_pos rfl] at this; exact this, by omega⟩
  · exact ⟨_, _, run_then rfl e rfl, by rw [if_neg e] at this; exact this, by omega⟩
open scoped Counted in
theorem tagShown_made (k : Kit G) : Made (2 ^ 11 + 2 ^ 9) fun c => ∀ E β π [Lends E G k β π] (x : Tag G) w,
    _root_.Cost.both cnt (_root_.Cost.both (digest β) (mostly vals)) x w → Ev E w x (asKey Counted.tagged (tagBits β)) c (2 ^ 38 + 2 ^ 19 + 2 * π) :=
  ⟨_, fun E β π _ x w h => by
    have : Has _ x w := ⟨h⟩
    have hd : Ev E w x.2.1 (digest β) _ _ := Ev.want
    have g : Ev E w ((seats x.2.1.task).map fun j => canon long (x.2.2 j)).reverse (many (sized 696254465) 256) _ _ :=
      Ev.revMap inferInstance fun j => have := ev_entry (e := x.2.2) (E := E) (v := pair w j.w) Ev.want (ev_snd j.ok); inferInstance
    have g' : Ev E w ((seats x.2.1.task).map fun j => canon long (x.2.2 j)).reverse.reverse _ _ _ := inferInstance
    refine (((ev x.1 (r := cnt)).two ((ev_dkey hd).two g'.coded)).as ?_).le (by simp only [sizes]; omega)
    rintro _ ⟨_, _, rfl, p, _, _, rfl, q, r⟩
    exact ⟨by rw [p.1, q.1, r.1, List.reverse_reverse]; rfl, by
      have := p.2; have := q.2; have := r.2; simp only [Val.size, keyBits, tagBits] at *; omega⟩, Sized.out.trans (by decide +kernel)⟩
theorem tag_made (k : Kit G) : Made (2 ^ 13) fun c => ∀ E β π [Lends E G k β π] (l : List (Tag G)) (x : Tag G) wl wx, tagged β l wl →
    _root_.Cost.both cnt (_root_.Cost.both (digest β) (mostly vals)) x wx → Ev E (pair wl wx) (x :: l) (tagged β) c (170 * 2 ^ 38 + 360 * π) :=
  ⟨_, fun E β π L l x wl wx h h' => by
    have : Has (tagged β) l wl := ⟨h⟩; have : Has _ x wx := ⟨h'⟩
    have hd : Ev E (pair wl wx) x.2.1 (digest β) _ _ := Ev.want
    have hj : Ev E (pair wl wx) x.1 cnt _ _ := Ev.want
    have := L.large
    refine' ((((ev_tagsAt (l := l) Ev.want hd).keep fun u p => keyedBy.put (P := Fine) (key := dkey) (r := tagsAt) (f := tagParts l)
      (f' := tagParts (x :: l)) (x := x.2.1) (y := tagParts (x :: l) x.2.1) ((Ev.want (e := l) (r := tagged β)).place 0 fun _ u => u.1) (ev_dkey hd.inRound) ?a
      (fun z hz => dkey_inj (digest.fine h'.2.1) hz) rfl fun z _ e => ?b).two (((ev_snd h').comp ((tagShown_made k).spec E β π x)).two
        (⟨_, _, rfl, rfl, le_rfl⟩ : Ev E (pair wl wx) () (same wl.snd) (.comp .snd .fst) 3))).as ?f).le ?c
    case a =>
      have : Has (_root_.Cost.both _ _) (tagParts l x.2.1) u := ⟨p⟩
      refine' ev_pair (table.put (f := (tagParts l x.2.1).1) Ev.want hj.inRound (ev_true trivial) (by simp [tagParts])
        fun z e => by simp [tagParts, e.symm]) (Ev.walk (l := seats x.2.1.task) (x := (tagParts l x.2.1).2) (fun d =>
          keyedBy (fun y => y.2.1 ∈ seats x.2.1.task ∧ Brief y.2.2) ekey (fun _ => sized 2)
            fun y => (tagParts l x.2.1).2 y ∨ y.1 = x.1 ∧ y.2.1 ∈ d ∧ x.2.2 y.2.1 = y.2.2) inferInstance inferInstance
        (fun _ g => by simpa using g) (fun d y t e u' s q g => ?d) fun _ g y hy => ?e)
      case d =>
        have : Has _ _ u' := ⟨q⟩
        have he : Ev E (pair (pair (pair (pair wl wx) u) s) u') (x.2.2 y) vals _ _ := ev_entry Ev.want (ev_snd q)
        refine (keyedBy.put (y := True) (Ev.soFar g) (ev_ekey (i := x.1) Ev.wantCode (ev_snd q) he) (ev_true trivial)
          (fun z hz => ekey_inj hz.2 (he.fact fun _ g => g.2)) (by simp) fun z _ e => ?_).as fun _ => id
        simp only [List.mem_append, List.mem_singleton, eq_iff_iff]
        refine or_congr_right (and_congr_right fun e₁ => and_congr_left fun e₂ => or_iff_left fun e₃ => e ?_)
        exact Prod.ext e₁ (Prod.ext e₃ (e₃ ▸ e₂.symm))
      case e => convert g y hy using 1; simp [tagParts, hy.1, or_comm, eq_comm]
    case b => simp [tagParts, e.symm]
    case f =>
      rintro _ ⟨_, _, rfl, p, _, _, rfl, q, rfl⟩
      exact ⟨p, show pair _ _ = _ by rw [q.1, h.2.1]; rfl, List.forall_mem_cons.2 ⟨q.1 ▸ q.2, h.2.2⟩⟩
    case c => simp only [sizes, keyBits]; omega, Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code
