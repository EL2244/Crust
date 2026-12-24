import Sylvanite.Proof.Math.Passwords.RaidClashTr
import Sylvanite.Proof.Math.Passwords.HardenStrayInv
/-! The service's step, and the client's sessions. -/
namespace Sylvanite.Pw.Raid.Clash
open Final Final.Uc Sylvanite.Comp
open Harden (Ask serve readMsg)
open Harden.Stray (Tri Hashed Local forall₂_map mem_of_lookup)
variable [Channel]

variable {L : Bytes → Prop} {f : Bytes → Block} {F : ℕ → Bytes → Bytes → Bytes} {hard : Stretch → Bytes → Bytes → Bytes}
  {ver : Bool}

variable (L f) in
/-- No two strings of `L` have hashes under `f` with the same first `digestBytes` bytes. -/
def Apart : Prop := ∀ a b, L a → L b → first num(digestBytes) (f a) = first num(digestBytes) (f b) → a = b

theorem hashL {K St SK σ} {Tr : ∀ q : Call K St SK, σ → q.Ans → σ → Prop}
    (h : ∀ b s r t, Tr (.block b) s r t → (r = f b ∧ t = s) ∧ L b) {s E} (n l fs) :
    Tri Tr (hash n l fs) s (fun a t => (a = hashF f n l fs ∧ L (frame l fs)) ∧ t = s) E :=
  (Tri.call _).map fun _ _ e => ⟨⟨by rw [(h _ _ _ _ e).1.1]; rfl, (h _ _ _ _ e).2⟩, (h _ _ _ _ e).1.2⟩

def sstr (a : Ask) : Bytes := frame "seen" [a.1, a.2.1, a.2.2]
variable (f) in
def sid (a : Ask) : Bytes := hashF f num(digestBytes) "seen" [a.1, a.2.1, a.2.2]
theorem Apart.sid (h : Apart L f) {a b} (ha : L (sstr a)) (hb : L (sstr b)) (e : sid f a = sid f b) : a = b := by
  have := frame_same.1 (h _ _ ha hb e)
  simp only [List.cons.injEq, and_true] at this
  exact Prod.ext this.1 (Prod.ext this.2.1 this.2.2)

variable (L f) in
/-- The calls of the service, with the log of evaluations. -/
def TrL : ∀ q : Pw.Call ℕ St' (Key ℕ), List Ask × V → q.Ans → List Ask × V → Prop
  | .block b, s, r, t => (r = f b ∧ t = s) ∧ L b
  | .oprf (.evaluate k tag req), s, r, t => t = (r.toList.map (fun _ => (k.1, tag, req)) ++ s.1,
      { s.2 with answers := r.toList.map ((k.2, tag, req), ·) ++ s.2.answers })
  | _, _, _, _ => True

theorem logged_tr (q l s) : Along (Tr L f F hard ver) (fun o t => TrL L f q (l, s) o.1 (o.2, t)) (logged q l) s := by
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _
  case block => exact fun _ _ e => ⟨⟨e.1.1, by rw [e.1.2]⟩, e.2⟩
  case evaluate => exact fun r _ e => by cases e; cases r <;> rfl
  all_goals exact fun _ _ _ => trivial

structure Ext (s t : List Ask × V) : Prop where
  keys : t.2.keys = s.2.keys
  held : t.2.held = s.2.held
  sessions : t.2.sessions = s.2.sessions
  answers : s.2.answers ⊆ t.2.answers
  log : s.1 ⊆ t.1
theorem Ext.rfl' (s) : Ext s s := ⟨rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _⟩
theorem Ext.trans {s t u} (h : Ext s t) (h' : Ext t u) : Ext s u :=
  ⟨h'.1.trans h.1, h'.2.trans h.2, h'.3.trans h.3, List.Subset.trans h.4 h'.4, List.Subset.trans h.5 h'.5⟩

variable (L f) in
/-- A cache entry is the answer to a logged request. -/
def Entered (s : List Ask × V) (e : Bytes × Bytes) : Prop :=
  ∃ a ∈ s.1, ∃ i, s.2.keys.idxOf? (some a.1) = some i ∧ ((i, a.2), e.2) ∈ s.2.answers ∧ e.1 = sid f a ∧ L (sstr a)
theorem Entered.ext {s t e} (h : Entered L f s e) (x : Ext s t) : Entered L f t e :=
  let ⟨a, m, i, k, b, c⟩ := h; ⟨a, x.log m, i, x.keys ▸ k, x.answers b, c⟩

/-- The response has the right length and is the server's. -/
def Fits (s : List Ask × V) (tag : Bytes) (i len : ℕ) (req r : Bytes) : Prop :=
  r.length = len ∧ ((i, tag, req), r) ∈ s.2.answers
theorem Fits.ext {s t g i n q r} (h : Fits s g i n q r) (x : Ext s t) : Fits t g i n q r := ⟨h.1, x.answers h.2⟩

theorem answers_tri (A : Apart L f) {seen kref tag i len} (reqs : List Bytes) {s} (hl : ∀ q ∈ reqs, L (sstr (kref, tag, q))) (hi : s.2.keys.idxOf? (some kref) = some i)
    (hs : ∀ id r, seen id = some r → Entered L f s (id, r)) :
    Tri (TrL L f) (answers seen tag (reqs.map fun q => ((kref, i), q, sid f (kref, tag, q), len))) s
      (fun o t => Ext s t ∧ (∀ e ∈ o.2, Entered L f t e) ∧
        ∀ b ∈ o.1, ∃ rs, b = rs.flatten ∧ List.Forall₂ (Fits t tag i len) reqs rs) (Ext s) := by
  induction reqs generalizing s with
  | nil => exact .pure' ⟨.rfl' _, by simp, by simp⟩
  | cons q qs ih =>
    simp only [List.map_cons, answers]
    split
    · rename_i r e
      obtain ⟨e, l⟩ := Option.filter_eq_some_iff.1 e
      refine (ih (fun q m => hl q (.tail _ m)) hi hs).map fun o t h => ⟨h.1, h.2.1, fun b hb => ?_⟩
      obtain ⟨b, hb', rfl⟩ := Option.map_eq_some_iff.1 hb
      obtain ⟨rs, rfl, h'⟩ := h.2.2 b hb'
      refine ⟨r :: rs, rfl, .cons (Fits.ext ⟨by simpa using l, ?_⟩ h.1) h'⟩
      obtain ⟨a, m, j, k, x, y, z⟩ := hs _ _ e
      cases A.sid (hl q (.head _)) z y
      cases hi.symm.trans k; exact x
    · refine (Tri.call _).bind fun r t e => ?_
      cases e
      rcases r with _ | r
      · exact .pure' ⟨.rfl' _, by simp, by simp⟩
      have x : Ext s ((kref, tag, q) :: s.1, { s.2 with answers := ((i, tag, q), r) :: s.2.answers }) :=
        ⟨rfl, rfl, rfl, List.subset_cons_self .., List.subset_cons_self ..⟩
      have en : Entered L f ((kref, tag, q) :: s.1, { s.2 with answers := ((i, tag, q), r) :: s.2.answers })
          (sid f (kref, tag, q), r) := ⟨_, .head _, i, hi, .head _, rfl, hl q (.head _)⟩
      dsimp only
      split_ifs with l
      · exact .pure' ⟨x, by simpa using en, by simp⟩
      refine ((ih (s := (_, _)) (fun q m => hl q (.tail _ m)) (x.keys ▸ hi) fun id r e => (hs id r e).ext x).mono (fun _ _ e => e) fun _ => x.trans).map
        fun o t h => ⟨x.trans h.1, by simpa using ⟨en.ext h.1, fun a b => h.2.1 (a, b)⟩, fun b hb => ?_⟩
      obtain ⟨b, hb', rfl⟩ := Option.map_eq_some_iff.1 hb
      obtain ⟨rs, rfl, h'⟩ := h.2.2 b hb'
      exact ⟨r :: rs, rfl, .cons (Fits.ext ⟨by simpa using l, .head _⟩ h.1) h'⟩

variable (shape : Bytes → Option Shape)

theorem serve_tri (A : Apart L f) {keys seen rates tenant msg now full q s}
    (hk : ∀ k ∈ keys, k.2.1 = k.1 ∧ s.2.keys.idxOf? (some k.1) = some k.2.2)
    (hs : ∀ id r, seen id = some r → Entered L f s (id, r)) :
    Tri (TrL L f) (serve shape keys seen rates tenant msg now full q) s
      (fun o t => Ext s t ∧ (∀ e ∈ o.2.1, Entered L f t e) ∧ ∀ b ∈ o.1, ∀ h kref reqs tg sh,
        readMsg.all msg = .ok (h, kref, reqs) → tag "harden" tenant h = .ok tg → shape kref = some sh →
        ∃ i, s.2.keys.idxOf? (some kref) = some i ∧ ∃ rs, b = rs.flatten ∧ List.Forall₂ (Fits t tg i sh.resp) reqs rs) (Ext s) := by
  have H : Hashed f (TrL L f) := fun _ _ _ _ e => e.1
  have r := Ext.rfl' s
  refine (Tri.lift _ fun _ => r).step fun ⟨h, kref, reqs⟩ e₀ => (Tri.lift _ fun _ => r).step fun tg e₁ => ?_
  unfold evaluate
  refine (Tri.mapM (p := fun a w => ∃ i sh, s.2.keys.idxOf? (some kref) = some i ∧ shape kref = some sh ∧
    w = ((kref, i), a.2, sid f (kref, tg, a.2), sh.resp) ∧ L (sstr (kref, tg, a.2))) _ fun a ha => ?_).step fun w hw => ?_
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha
    refine (Tri.need _ fun _ => r).step fun k ek => (Tri.need _ fun _ => r).step fun sh es =>
      (Tri.check _ fun _ => r).step fun _ _ => (hashL (fun _ _ _ _ e => e) ..).step fun _ e => .pure' ⟨⟨k.2, sh, ?_, es, ?_, e.2⟩, rfl⟩
    · exact (hk _ (mem_of_lookup ek)).2
    · obtain ⟨k, i⟩ := k
      cases (hk _ (mem_of_lookup ek)).1
      rw [e.1]; rfl
  have hl : ∀ q ∈ reqs, L (sstr (kref, tg, q)) := fun q m => by
    rw [List.forall₂_map_left_iff] at hw
    obtain ⟨n, rfl⟩ := List.mem_iff_get.1 m
    obtain ⟨_, _, -, -, -, e⟩ := hw.get n.2 (hw.length_eq ▸ n.2)
    exact e
  obtain ⟨i, len, hi, rfl⟩ : ∃ i len, (reqs ≠ [] → s.2.keys.idxOf? (some kref) = some i ∧
      ∃ sh, shape kref = some sh ∧ sh.resp = len) ∧
      w = reqs.map fun q => ((kref, i), q, sid f (kref, tg, q), len) := by
    rcases reqs with _ | ⟨q, qs⟩
    · cases hw; exact ⟨0, 0, by simp, rfl⟩
    · obtain ⟨i, sh, a, b, -⟩ : ∃ i sh, s.2.keys.idxOf? (some kref) = some i ∧ shape kref = some sh ∧ True := by
        cases hw with | cons h _ => obtain ⟨i, sh, a, b, -⟩ := h; exact ⟨i, sh, a, b, trivial⟩
      refine ⟨i, sh.resp, fun _ => ⟨a, sh, b, rfl⟩, ?_⟩
      rw [List.forall₂_map_left_iff] at hw
      exact forall₂_map (hw.imp fun _ _ ⟨_, _, a', b', e⟩ => by
        cases a.symm.trans a'; cases b.symm.trans b'; exact e.1)
  have ne : reqs ≠ [] := by
    simp only [Parser.all_eq_ok, readMsg, Parser.bind_eq_ok, requests_eq_ok, Parser.pure_apply, Except.ok.injEq,
      Prod.mk.injEq] at e₀
    obtain ⟨_, _, -, _, _, -, _, _, e, ⟨-, -, rfl⟩, -⟩ := e₀
    rintro rfl; simp at e
  replace hi := hi ne
  obtain ⟨hi, sh, es, rfl⟩ := hi
  have z : Tri (TrL L f) (answers seen tg (reqs.map fun q => ((kref, i), q, sid f (kref, tg, q), sh.resp)) >>= fun o =>
      if o.2 = [] then pure (o.1, o.2, q) else spend rates tg now full o.2.length true q >>= fun b => pure (o.1, o.2, b))
      s _ (Ext s) :=
    (answers_tri A reqs hl hi hs).bind (T := fun o t => Ext s t ∧ (∀ e ∈ o.2.1, Entered L f t e) ∧
      ∀ b ∈ o.1, ∃ rs, b = rs.flatten ∧ List.Forall₂ (Fits t tg i sh.resp) reqs rs) fun o t e => by
      split_ifs
      exacts [.pure' e, (H.spend e.1 ..).step fun _ _ => .pure' e]
  have z := z.mono (P' := fun o t => Ext s t ∧ (∀ e ∈ o.2.1, Entered L f t e) ∧ ∀ b ∈ o.1, ∀ h kref reqs tg sh,
      readMsg.all msg = .ok (h, kref, reqs) → tag "harden" tenant h = .ok tg → shape kref = some sh →
      ∃ i, s.2.keys.idxOf? (some kref) = some i ∧ ∃ rs, b = rs.flatten ∧ List.Forall₂ (Fits t tg i sh.resp) reqs rs) fun o t e =>
    ⟨e.1, e.2.1, fun b hb _ _ _ _ _ a₀ a₁ a₂ => by
      cases e₀.symm.trans a₀; cases e₁.symm.trans a₁; cases es.symm.trans a₂
      exact ⟨i, hi, e.2.2 b hb⟩⟩
  simp only [pure_bind]
  split_ifs
  · simp only [discard, Functor.mapConst, Function.comp_def]
    exact Tri.step (p := fun _ => True) ((H.spend r ..).map fun _ _ e => e) fun _ _ => z
  · exact z

/-! ### Sessions -/

structure Keep (s t : V) : Prop where
  keys : t.keys = s.keys
  held : t.held = s.held
  answers : t.answers = s.answers
  sessions : s.sessions <+: t.sessions
theorem Keep.rfl' (s) : Keep s s := ⟨rfl, rfl, rfl, List.prefix_rfl⟩
theorem Keep.trans {s t u} (h : Keep s t) (h' : Keep t u) : Keep s u :=
  ⟨h'.1.trans h.1, h'.2.trans h.2, h'.3.trans h.3, h.4.trans h'.4⟩

/-- Distinct open sessions for the requests. -/
def Ready (mk : Bytes → Session) (len : ℕ) (ss : List (Option Session)) : List (Pending St') → List Bytes → Prop
  | [], [] => True
  | p :: ps, r :: rs => ∃ j, p = (.inl j, len) ∧ ss[j]?.join = some (mk r) ∧ (∀ p' ∈ ps, p'.1 ≠ .inl j) ∧
      Ready mk len ss ps rs
  | _, _ => False

/-- The sessions that a list names. -/
def Ids (ps : List (Pending St')) (j : ℕ) : Prop := ∃ p ∈ ps, p.1 = .inl j

theorem Ready.congr {mk len ss ss' ps rs} (h : Ready mk len ss ps rs)
    (e : ∀ j, Ids ps j → j < ss.length → ss'[j]? = ss[j]?) : Ready mk len ss' ps rs := by
  induction ps generalizing rs with
  | nil => cases rs <;> exact h
  | cons p ps ih =>
    rcases rs with _ | ⟨r, rs⟩; · exact h
    obtain ⟨k, rfl, a, b, c⟩ := h
    exact ⟨k, rfl, by rwa [e k ⟨_, .head _, rfl⟩ (List.getElem?_eq_some_iff.1 (Option.join_eq_some_iff.1 a)).1], b,
      ih c fun j ⟨p, m, x⟩ => e j ⟨p, .tail _ m, x⟩⟩

theorem Ready.lt {mk len ss ps rs j} (h : Ready mk len ss ps rs) (hj : Ids ps j) : j < ss.length := by
  induction ps generalizing rs with
  | nil => obtain ⟨_, m, -⟩ := hj; cases m
  | cons p ps ih =>
    rcases rs with _ | ⟨r, rs⟩; · exact h.elim
    obtain ⟨k, rfl, a, -, c⟩ := h
    obtain ⟨p, m, x⟩ := hj
    rcases List.mem_cons.1 m with rfl | m
    · cases x; exact (List.getElem?_eq_some_iff.1 (Option.join_eq_some_iff.1 a)).1
    · exact ih c ⟨p, m, x⟩

theorem asks_tri {kref k tag x sh} (n : ℕ) {s : V} (hk : s.held[k]?.join = some kref) (hs : shape kref = some sh) :
    Tri (Tr L f F hard ver) ((List.replicate n ()).mapM fun _ => ask shape (kref, k) tag x) s
      (fun o t => Keep s t ∧ (∀ p ∈ o, ∃ j, s.sessions.length ≤ j ∧ p.2.1 = .inl j) ∧
        ∃ reqs : List Bytes, reqs.length = n ∧ (∀ q ∈ reqs, q.length < 2 ^ 32) ∧ o.map Prod.fst = reqs.map put32 ∧
          Ready (⟨kref, tag, ·, [x], true⟩) sh.resp t.sessions (o.map Prod.snd) reqs) (Keep s) := by
  induction n generalizing s with
  | zero => exact .pure' ⟨.rfl' _, by simp, [], rfl, by simp, rfl, trivial⟩
  | succ n ih =>
    rw [List.replicate_succ, List.mapM_cons]
    refine Tri.bind (P := fun o t => ∃ q, q.length < 2 ^ 32 ∧ o = (put32 q, .inl s.sessions.length, sh.resp) ∧
      t = { s with sessions := s.sessions ++ [some ⟨kref, tag, q, [x], true⟩] }) ?_ ?_
    · refine (Tri.need _ fun _ => .rfl' _).step fun sh' e => (Tri.call _).bind ?_
      rintro r _ ⟨o, rfl, h⟩
      cases hs.symm.trans e
      refine (Tri.need _ fun _ => ⟨rfl, rfl, rfl, List.prefix_append ..⟩).step fun ⟨q, st⟩ e =>
        (Tri.check _ fun _ => ⟨rfl, rfl, rfl, List.prefix_append ..⟩).step fun _ l => .pure' ?_
      obtain ⟨rfl, ref, a, rfl⟩ := h _ e
      cases hk.symm.trans a
      exact ⟨q, by simpa using l, rfl, rfl⟩
    · rintro _ _ ⟨q, l, rfl, rfl⟩
      refine ((ih (s := { s with sessions := s.sessions ++ [some ⟨kref, tag, q, [x], true⟩] }) hk).mono
        (fun _ _ e => e) fun _ e => ⟨e.1, e.2, e.3, (List.prefix_append ..).trans e.4⟩).bind ?_
      rintro o t ⟨kp, ge, reqs, rfl, lt, e, rd⟩
      have pf := kp.4
      refine .pure' ⟨⟨kp.1, kp.2, kp.3, (List.prefix_append ..).trans pf⟩, ?_, q :: reqs, rfl,
        List.forall_mem_cons.2 ⟨l, lt⟩, by simp [e], _, rfl, ?_, ?_, rd⟩
      · refine List.forall_mem_cons.2 ⟨⟨_, le_rfl, rfl⟩, fun p m => ?_⟩
        obtain ⟨j, a, b⟩ := ge p m
        exact ⟨j, by simp at a; omega, b⟩
      · obtain ⟨_, e⟩ := pf
        simp [← e]
      · intro p m e
        obtain ⟨p, m', rfl⟩ := List.mem_map.1 m
        obtain ⟨j, a, b⟩ := ge p m'
        cases b.symm.trans e
        simp at a

theorem Frame.rfl' (J s) : Frame J s s := ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
theorem Frame.trans {J J' J'' s t u} (h : Frame J s t) (h' : Frame J' t u) (a : ∀ j, J j → J'' j) (b : ∀ j, J' j → J'' j) :
    Frame J'' s u := ⟨h'.1.trans h.1, h'.2.trans h.2, h'.3.trans h.3, h'.4.trans h.4, fun k n =>
      (h'.5 k fun x => n (b k x)).trans (h.5 k fun x => n (a k x))⟩

theorem finalize_frame (ps b) (s : V) :
    Tri (Tr L f F hard ver) (finalize ps b) s (fun _ => Frame (Ids ps) s) (Frame (Ids ps) s) := by
  induction ps generalizing b s with
  | nil => exact .pure' (.rfl' ..)
  | cons p ps ih =>
    obtain ⟨st, n⟩ := p
    simp only [finalize]
    refine (Tri.check _ fun _ => .rfl' ..).step fun _ _ => (Tri.call _).bind fun y t e => ?_
    have fr : Frame (Ids ((st, n) :: ps)) s t := by
      cases st
      · exact e.1.trans (.rfl' (fun _ => False) _) (fun j x => ⟨_, .head _, by rw [x]⟩) fun _ => False.elim
      · cases e; exact .rfl' ..
    have tr : ∀ u, Frame (Ids ps) t u → Frame (Ids ((st, n) :: ps)) s u := fun u x =>
      fr.trans x (fun _ => id) fun j ⟨p, m, x⟩ => ⟨p, .tail _ m, x⟩
    exact (Tri.need _ fun _ => fr).step fun _ _ => ((ih _ t).mono (fun _ _ e => e) tr).bind fun _ u x => .pure' (tr u x)

theorem finalize_tri {kref tag x i len} {ps reqs rs} {s : V}
    (hr : Ready (⟨kref, tag, ·, [x], true⟩) len s.sessions ps reqs) (hi : s.keys.idxOf? (some kref) = some i)
    (ha : List.Forall₂ (fun q r => r.length = len ∧ ((i, tag, q), r) ∈ s.answers) reqs rs) :
    Tri (Tr L f F hard ver) (finalize ps rs.flatten) s
      (fun o _ => o = (List.replicate reqs.length (F i tag x), [])) fun _ => False := by
  induction reqs generalizing ps rs s with
  | nil => cases ha; cases ps; exacts [.pure' rfl, hr.elim]
  | cons q reqs ih =>
    obtain _ | @⟨_, r, _, rs, h, ha⟩ := ha
    rcases ps with _ | ⟨p, ps⟩; · exact hr.elim
    obtain ⟨j, rfl, a, b, c⟩ := hr
    simp only [finalize, List.flatten_cons, List.drop_left' h.1]
    refine (Tri.check _ (by simp [h.1])).step fun _ _ => (Tri.call _).bind ?_
    rintro y t ⟨fr, hy, -⟩
    rw [hy i _ x ⟨a, rfl, hi, by rw [List.take_left' h.1]; exact h.2⟩ rfl]
    refine Tri.step (p := (· = F i tag x)) (.pure' ⟨rfl, rfl⟩) ?_
    rintro _ rfl
    exact (ih (c.congr fun k ⟨p, m, e⟩ _ => fr.same k fun x => b p m (x ▸ e)) (fr.keys ▸ hi) (fr.answers ▸ ha)).bind
      fun o t e => .pure' (by rw [e]; rfl)

/-- `agree` changes only its own sessions, and gives the honest value on honest responses. -/
theorem agree_tri {kref tag x len ps reqs} (resp) {s : V} (ne : reqs ≠ [])
    (hr : Ready (⟨kref, tag, ·, [x], true⟩) len s.sessions ps reqs) {hon : Prop} {y}
    (ha : hon → ∃ i, s.keys.idxOf? (some kref) = some i ∧ y = F i tag x ∧ ∃ rs, resp = rs.flatten ∧
      List.Forall₂ (fun q r => r.length = len ∧ ((i, tag, q), r) ∈ s.answers) reqs rs) :
    Tri (Tr L f F hard ver) (agree ps resp) s (fun y' t => Frame (Ids ps) s t ∧ (hon → y' = y))
      fun t => Frame (Ids ps) s t ∧ ¬ hon := by
  by_cases h : hon
  · obtain ⟨i, hi, rfl, rs, rfl, hb⟩ := ha h
    refine Tri.bind (P := fun o t => Frame (Ids ps) s t ∧ o = (List.replicate reqs.length (F i tag x), []))
      ⟨((finalize_frame ps _ s).run.and (finalize_tri hr hi hb).run).mono fun r t e => by
        cases r; exacts [e.2.elim, e]⟩ ?_
    rintro _ t ⟨fr, rfl⟩
    obtain ⟨n, e⟩ : ∃ n, reqs.length = n + 1 := ⟨reqs.length - 1, by have := List.length_pos_iff.2 ne; omega⟩
    rw [e]
    refine (Tri.need _ (by simp [List.replicate_succ])).step fun y ey => ?_
    obtain rfl : F i tag x = y := by simpa [List.replicate_succ] using ey
    exact (Tri.check _ (by simp)).step fun _ _ => .pure' ⟨fr, fun _ => rfl⟩
  · exact ((finalize_frame ps _ s).mono (fun _ _ e => e) fun _ e => ⟨e, h⟩).bind fun o t fr =>
      (Tri.need _ fun _ => ⟨fr, h⟩).step fun _ _ => (Tri.check _ fun _ => ⟨fr, h⟩).step fun _ _ =>
        .pure' ⟨fr, fun x => (h x).elim⟩

/-- In the verifiable functionality it gives the honest key's value, if any. -/
theorem agree_ver (hv : ver) {kref tag x len ps reqs i} (resp) {s : V} (ne : reqs ≠ [])
    (hr : Ready (⟨kref, tag, ·, [x], true⟩) len s.sessions ps reqs) (hi : s.keys.idxOf? (some kref) = some i) :
    Tri (Tr L f F hard ver) (agree ps resp) s (fun y t => Frame (Ids ps) s t ∧ y = F i tag x) (Frame (Ids ps) s) := by
  have one : Tri (Tr L f F hard ver) (finalize ps resp) s (fun o _ => o.1.head? = some (F i tag x)) fun _ => True := by
    rcases reqs with _ | ⟨q, reqs⟩; · exact (ne rfl).elim
    rcases ps with _ | ⟨p, ps⟩; · exact hr.elim
    obtain ⟨j, rfl, a, -, -⟩ := hr
    simp only [finalize]
    refine (Tri.check _ fun _ => trivial).step fun _ _ => (Tri.call _).bind ?_
    rintro y t ⟨-, -, hy⟩
    exact (Tri.need _ fun _ => trivial).step fun z ez =>
      ((finalize_frame ps _ t).mono (fun _ _ e => e) fun _ _ => trivial).bind fun o _ _ =>
        .pure' (congrArg some (hy hv i _ x z (by simpa using a) hi rfl ez))
  refine Tri.bind (P := fun o t => Frame (Ids ps) s t ∧ o.1.head? = some (F i tag x))
    ⟨((finalize_frame ps _ s).run.and one.run).mono fun r t e => by cases r; exacts [e.1, e]⟩ ?_
  rintro o t ⟨fr, e⟩
  exact (Tri.need _ fun _ => fr).step fun y ey => (Tri.check _ fun _ => fr).step fun _ _ =>
    .pure' ⟨fr, Option.some.inj (ey.symm.trans e)⟩

end Sylvanite.Pw.Raid.Clash
