import Sylvanite.Proof.Math.Passwords.RaidClashSend
/-! The invariant of the raid on paths without collisions. -/
namespace Sylvanite.Pw.Raid.Clash
open Final Final.Uc Sylvanite.Comp
open Harden (Ask Cfg Net Web Waiting Opened Record serve readMsg start enrol verify rekey enrolled verified)
open Harden.Stray (Tri Hashed Local mem_of_lookup IsX OpenedOk read_bytes read_handle idx_append)
variable [Channel]

variable {L : Bytes → Prop} {f : Bytes → Block} {F : ℕ → Bytes → Bytes → Bytes} {hard : Stretch → Bytes → Bytes → Bytes}
  {ver : Bool}
  {shape : Bytes → Option Shape} {rates : Rate × Rate}

variable (f hard) in
def rstr (c : Stretch) (k t x y : Bytes) : Bytes :=
  frame "rw" [k, t, c.bytes, hashF f 32 "salt" [k, t], x, y, hard c (hashF f 32 "salt" [k, t]) y]
def estr (key head : Bytes) (ctx : List Bytes) : Bytes := frame "envelope tag" (key :: head :: ctx)

section
variable {s : V} {E : V → Prop}
theorem rwL (c k tg x y) : Tri (Tr L f F hard ver) (rw c k tg x y) s
    (fun a t => (a = rwF f hard c k tg x y ∧ L (rstr f hard c k tg x y)) ∧ t = s) E :=
  ((tr_local L f F hard ver).block.hash ..).step fun _ e =>
    Tri.step ((Tri.call _).mono ((tr_local L f F hard ver).hard _ _ _ _)) fun _ e' => by
      subst e e'; exact hashL (fun _ _ _ _ e => e) ..
theorem encloseL (k c) {x : Bytes} (hx : x.length = 32) : Tri (Tr L f F hard ver) (enclose k c x) s
    (fun a t => (∃ n : Bytes, n.length = 32 ∧ a = encloseF f k c x n ∧ L (estr k (a.take 64) c)) ∧ t = s) E :=
  ((tr_local L f F hard ver).rand' _).step fun n e => ((tr_local L f F hard ver).block.mask ..).step fun _ e₁ =>
    (hashL (fun _ _ _ _ e => e) ..).step fun _ e₂ => .pure' ⟨⟨n, e, by subst e₁; rw [e₂.1]; rfl, by
      rw [List.take_left' (by simp [e₁, e, hx])]; exact e₂.2⟩, rfl⟩
theorem discloseL (k c e) (he : (∀ x, discloseF f k c e ≠ .ok x) → E s) : Tri (Tr L f F hard ver) (disclose k c e) s
    (fun a t => (discloseF f k c e = .ok a ∧ L (estr k (e.take 64) c)) ∧ t = s) E :=
  (Tri.check _ fun x => he (by simp at x; simp [discloseF, x])).step fun _ e₀ =>
    (hashL (fun _ _ _ _ e => e) ..).step fun _ e₁ =>
    (Tri.check _ fun x => he (by rw [e₁.1] at x; simp at x; simp [discloseF, x])).step fun _ e₂ =>
      ((tr_local L f F hard ver).block.mask ..).mono fun _ _ e₃ =>
        ⟨⟨by rw [e₁.1] at e₂; simp at e₀ e₂; simp [discloseF, e₀, e₂, e₃.1], e₁.2⟩, e₃.2⟩
end

variable (shape) in
/-- The first step has made the message `m`, and its sessions are open. -/
def Started (tenant m : Bytes) (p : Waiting St') (v : V) : Prop :=
  tag "harden" tenant p.record.handle = .ok p.tag ∧ p.record.kref.length < 256 ∧ p.record.handle.length = 32 ∧
    ∃ sh reqs, shape p.record.kref = some sh ∧ reqs ≠ [] ∧ readMsg.all m = .ok (p.record.handle, p.record.kref, reqs) ∧
      Ready (⟨p.record.kref, p.tag, ·, [p.x], true⟩) sh.resp v.sessions p.states reqs

theorem Started.congr {tenant m p v t} (h : Started shape tenant m p v)
    (e : ∀ j, Ids p.states j → j < v.sessions.length → t.sessions[j]? = v.sessions[j]?) : Started shape tenant m p t :=
  let ⟨a, b, c, sh, reqs, d, g, i, r⟩ := h; ⟨a, b, c, sh, reqs, d, g, i, r.congr e⟩

structure WebOk (v : V) (tenant : Bytes) (w : Web ℕ) : Prop where
  tenant : w.tenant = tenant
  keys : ∀ k ∈ w.key :: w.older, v.held[k.2]?.join = some k.1
  ok : w.stretch.ok

theorem start_tri {v tenant w} (hw : WebOk v tenant w) (account x) {r : Record} (hr : r.handle.length = 32) {n}
    (hn : n = 1 ∨ n = 2) : Tri (Tr L f F hard ver) (start shape w account x r n) v
      (fun o t => (Keep v t ∧ Started shape tenant o.1 o.2 t ∧ ∀ j, Ids o.2.states j → v.sessions.length ≤ j) ∧
        o.2.record = r ∧ o.2.x = x ∧ o.2.account = account) (Keep v) := by
  have k₀ := Keep.rfl' v
  refine (Tri.need _ fun _ => k₀).step fun k ek => (Tri.lift _ fun _ => k₀).step fun tg et =>
    (Tri.lift _ fun _ => k₀).step fun y ey => ?_
  have hk := hw.keys _ (mem_of_lookup ek)
  cases es : shape r.kref with
  | none =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [List.replicate_succ, List.mapM_cons, ask, es, bind_assoc]
    exact (Tri.need _ fun _ => k₀).step fun _ e => by cases e
  | some sh =>
    refine (asks_tri shape n hk es).bind ?_
    rintro o t ⟨kp, ge, reqs, l, lt, e, rd⟩
    refine .pure' ⟨⟨kp, ⟨hw.tenant ▸ et, (put8_eq_ok.1 ey).1, hr, sh, reqs, es, by rintro rfl; simp at l; omega, ?_, rd⟩,
      ?_⟩, rfl, rfl, rfl⟩
    · rw [Parser.all_eq_ok, readMsg, List.append_assoc, Parser.bind_of_ok (take_append hr _),
        Parser.bind_of_ok (field8_eq_ok.2 ⟨y, ey, rfl⟩),
        Parser.bind_of_ok (requests_eq_ok.2 ⟨lt, by rw [e, List.append_nil], by rw [l]; exact hn.imp (⟨·, rfl⟩) id⟩)]
      rfl
    · rintro j ⟨p, m, x⟩
      obtain ⟨p, m', rfl⟩ := List.mem_map.1 m
      obtain ⟨j', a, b⟩ := ge p m'
      cases b.symm.trans x; exact a

variable (L f F hard) in
def MadeOk (pw : Option (PMF Bytes × Bytes)) (keys : List (Option Bytes)) (m : Made) : Prop :=
  ∃ (r : Record) (t x y n : Bytes), Record.read.all m.record = .ok r ∧ tag "harden" m.tenant r.handle = .ok t ∧
    IsX f pw x ∧ n.length = 32 ∧ m.secret.length = 32 ∧
    r.envelope = encloseF f (rwF f hard r.stretch r.kref t x y) [str "harden", m.account] m.secret n ∧
    L (rstr f hard r.stretch r.kref t x y) ∧
    L (estr (rwF f hard r.stretch r.kref t x y) (r.envelope.take 64) [str "harden", m.account]) ∧
    (m.rogue = false → ∃ i, keys.idxOf? (some r.kref) = some i ∧ y = F i t x)

variable (f) in
def KindOk (pw : Option (PMF Bytes × Bytes)) (made : List Made) (tenant : Bytes) (p : Waiting St') : Kind → Prop
  | .set s => p.record.stretch.ok ∧ IsX f pw p.x ∧ s.length = 32
  | .named .. => IsX f pw p.x
  | .own i hidden _ => ∃ m, made[i]? = some m ∧ Record.read.all m.record = .ok p.record ∧ tenant = m.tenant ∧
      p.account = m.account ∧ (hidden → IsX f pw p.x)

theorem KindOk.grow {pw made t p k} (h : KindOk f pw made t p k) (l) : KindOk f pw (made ++ l) t p k := by
  cases k
  exacts [h, h, let ⟨m, a, b⟩ := h; ⟨m, by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1], b⟩]

variable (L f F hard shape) in
structure Inv (s : Site ℕ St' ℕ) (v : V) : Prop where
  secrets : ∀ k ∈ s.secrets, v.keys.idxOf? (some k.1) = some k.2
  keys : ∀ k ∈ s.keys, v.held[k.2]?.join = some k.1
  cache : ∀ e ∈ s.cache, Entered L f (s.asked, v) e
  opened : ∀ o ∈ s.opened, OpenedOk f s.pw o
  made : ∀ m ∈ s.made, MadeOk L f F hard s.pw v.keys m
  jobs : ∀ (j : ℕ) (x : Job St'), s.jobs[j]?.join = some x → Started shape x.tenant x.msg x.p v ∧ KindOk f s.pw s.made x.tenant x.p x.kind
  apart : ∀ (j k : ℕ) (x y : Job St'), j ≠ k → s.jobs[j]?.join = some x → s.jobs[k]?.join = some y →
    ∀ n, Ids x.p.states n → ¬ Ids y.p.states n
  fine : s.failed = false

/-- A reply of the service is made of the honest responses to the message's requests. -/
def Honest (shape : Bytes → Option Shape) (v : V) (tenant msg b : Bytes) : Prop :=
  ∀ h kref reqs tg sh, readMsg.all msg = .ok (h, kref, reqs) → tag "harden" tenant h = .ok tg → shape kref = some sh →
    ∃ i, v.keys.idxOf? (some kref) = some i ∧ ∃ rs, b = rs.flatten ∧
      List.Forall₂ (fun q r => r.length = sh.resp ∧ ((i, tg, q), r) ∈ v.answers) reqs rs

theorem send_along (A : Apart L f) {s v} (h : Inv L f F hard shape s v) (tenant msg n) :
    Along (Tr L f F hard ver) (fun o t => Inv L f F hard shape o.2 t ∧ o.2.jobs = s.jobs ∧
      ∀ b, o.1 = .ok b → Honest shape t tenant msg b) (s.send shape rates tenant msg n) v := by
  refine (Along.sim (logged_tr (F := F) (hard := hard) (ver := ver)) (serve_tri shape A (s := (s.asked, v)) ?_ ?_).run).bind ?_
  · intro k hk
    obtain ⟨k, hk', rfl⟩ := List.mem_map.1 hk
    obtain ⟨_, -, e⟩ := List.mem_filterMap.1 hk'
    exact ⟨rfl, h.secrets k (List.mem_of_getElem? e)⟩
  · intro id r e
    split_ifs at e
    exact h.cache _ (mem_of_lookup e)
  have b : ∀ {l t c q z}, Ext (s.asked, v) (l, t) → (∀ e ∈ c, e ∈ s.cache ∨ Entered L f (l, t) e) →
      Inv L f F hard shape { s with asked := l, cache := c, quota := q, calls := z } t := fun x c =>
    ⟨fun k m => x.keys ▸ h.secrets k m, fun k m => x.held ▸ h.keys k m,
      fun e m => (c e m).elim (fun m => (h.cache e m).ext x) id, h.opened, fun m e => x.keys ▸ h.made m e,
      fun j y e => ⟨(h.jobs j y e).1.congr fun _ _ _ => by rw [show _ = v.sessions from x.sessions], (h.jobs j y e).2⟩,
      h.apart, h.fine⟩
  rintro ⟨_ | ⟨out, fresh, q⟩, l⟩ t e
  · exact ⟨b e fun _ => .inl, rfl, by simp⟩
  · refine ⟨b e.1 fun x m => (List.mem_append.1 m).symm.imp id (e.2.1 x), rfl, fun r hr => ?_⟩
    cases out <;> cases hr
    exact fun h k r g z a b c => let ⟨i, x, y⟩ := e.2.2 _ rfl h k r g z a b c; ⟨i, e.1.keys ▸ x, y⟩

theorem join_append {β} {l : List (Option β)} {o x} {j : ℕ} (h : (l ++ [o])[j]?.join = some x) :
    l[j]?.join = some x ∨ (j = l.length ∧ o = some x) := by
  rcases lt_trichotomy j l.length with c | rfl | c
  · rw [List.getElem?_append_left c] at h; exact .inl h
  · exact .inr ⟨rfl, by simpa using h⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h

theorem Inv.keep {s v t} (h : Inv L f F hard shape s v) (x : Keep v t) : Inv L f F hard shape s t :=
  ⟨fun k m => x.keys ▸ h.secrets k m, fun k m => x.held ▸ h.keys k m, fun e m =>
    let ⟨a, m, i, p, q, r⟩ := h.cache e m; ⟨a, m, i, x.keys ▸ p, x.answers ▸ q, r⟩, h.opened,
    fun m e => x.keys ▸ h.made m e, fun j y e => ⟨(h.jobs j y e).1.congr fun n _ l => by
      obtain ⟨_, e⟩ := x.sessions; rw [← e, List.getElem?_append_left l], (h.jobs j y e).2⟩, h.apart, h.fine⟩

theorem begin_along {s v} (h : Inv L f F hard shape s v) {c : Cfg} {first}
    (h₁ : ∀ w, WebOk v c.tenant w → Tri (Tr L f F hard ver) (first w) v (fun o t =>
      (Keep v t ∧ Started shape c.tenant o.1 o.2.1 t ∧ ∀ j, Ids o.2.1.states j → v.sessions.length ≤ j) ∧
        KindOk f s.pw s.made c.tenant o.2.1 o.2.2) (Keep v)) :
    Along (Tr L f F hard ver) (fun o t => Inv L f F hard shape o.2 t) (s.begin c first) v := by
  have k₀ := Keep.rfl' v
  refine (Tri.step (p := WebOk v c.tenant) ?_ h₁).run.bind ?_
  · refine (Tri.check _ fun _ => k₀).step fun _ ok => (Tri.need _ fun _ => k₀).step fun key ek =>
      .pure' ⟨⟨rfl, fun k m => h.keys k ?_, by simp at ok; exact ok.1⟩, rfl⟩
    rcases List.mem_cons.1 m with rfl | m
    · exact List.mem_of_getElem? ek
    · obtain ⟨_, -, e⟩ := List.mem_filterMap.1 m; exact List.mem_of_getElem? e
  rintro (_ | ⟨m, p, b⟩) t x
  · have g := h.keep x
    have a : ∀ {j : ℕ} {y : Job St'}, (s.jobs ++ [none])[j]?.join = some y → s.jobs[j]?.join = some y := fun e =>
      (join_append e).resolve_right (by simp)
    exact ⟨g.1, g.2, g.3, g.4, g.5, fun j y e => g.6 j y (a e), fun j k x y n e e' => g.7 j k x y n (a e) (a e'), g.8⟩
  obtain ⟨⟨kp, st, ge⟩, ko⟩ := x
  have g := h.keep kp
  have old : ∀ {j : ℕ} {y : Job St'} {n}, s.jobs[j]?.join = some y → Ids y.p.states n → ¬ Ids p.states n := fun e a b => by
    obtain ⟨-, -, -, _, _, -, -, -, r⟩ := (h.jobs _ _ e).1
    exact absurd (r.lt a) (not_lt.2 (ge _ b))
  refine ⟨g.1, g.2, g.3, g.4, g.5, fun j y e => ?_, fun j k x y n e e' => ?_, g.8⟩
  · rcases join_append e with e | ⟨-, e⟩
    · exact g.6 j y e
    · cases e; exact ⟨st, ko⟩
  · rcases join_append e with a | ⟨i, a⟩ <;> rcases join_append e' with a' | ⟨i', a'⟩
    · exact g.7 j k x y n a a'
    · cases a'; exact fun _ => old a
    · cases a; exact fun _ a b => old a' b a
    · exact (n (i.trans i'.symm)).elim

theorem join_set {β} {l : List (Option β)} {j k : ℕ} {x} (h : (l.set j none)[k]?.join = some x) :
    k ≠ j ∧ l[k]?.join = some x := by
  by_cases e : j = k
  · subst e; rw [List.getElem?_set_self'] at h; revert h; cases l[j]? <;> simp
  · exact ⟨Ne.symm e, by rwa [List.getElem?_set_ne e] at h⟩

theorem tag_of {k c e z} (h : discloseF f k c e = .ok z) : first num(digestBytes) (f (estr k (e.take 64) c)) = e.drop 64 := by
  unfold discloseF at h; split_ifs at h with c; exact c.2

theorem own_tri (A : Apart L f) {pw} {v : V} {m : Made} {p : Waiting St'} {hidden : Bool} (hm : MadeOk L f F hard pw v.keys m)
    (rd : Record.read.all m.record = .ok p.record) (tg : tag "harden" m.tenant p.record.handle = .ok p.tag)
    (hh : p.record.handle.length = 32) (ac : p.account = m.account) (hx : hidden → IsX f pw p.x) (stale)
    {resp y₀} {hon : Prop} {Fr : V → Prop}
    (ag : Tri (Tr L f F hard ver) (agree p.states resp) v (fun y t => Fr t ∧ (hon → y = y₀)) fun t => Fr t ∧ ¬ hon)
    (hy : hon → ∃ i, v.keys.idxOf? (some p.record.kref) = some i ∧ y₀ = F i p.tag p.x) :
    Tri (Tr L f F hard ver) (verified p stale resp) v (fun a t => Fr t ∧ OpenedOk f pw a ∧ a.secret = m.secret)
      fun t => Fr t ∧ ¬ (hidden = true ∧ hon ∧ m.rogue = false) := by
  obtain ⟨r, tg', x, y, n, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉⟩ := hm
  obtain rfl : r = p.record := Except.ok.inj (a₁.symm.trans rd)
  obtain rfl : tg' = p.tag := Except.ok.inj (a₂.symm.trans tg)
  rw [verified, Waiting.rw, bind_assoc, ac]
  refine (ag.mono (fun _ _ e => e) fun _ e => ⟨e.1, fun x => e.2 x.2.1⟩).bind fun y' t e => (rwL ..).step ?_
  rintro _ ⟨rfl, lr⟩
  have ok := discloseF_encloseF f (rwF f hard p.record.stretch p.record.kref p.tag x y) [str "harden", m.account] a₅ a₄
  rw [← a₆] at ok
  refine Tri.step (discloseL _ _ _ fun no => ⟨e.1, fun c => no m.secret (by
    obtain ⟨i, b, c'⟩ := hy c.2.1
    obtain ⟨i', b', c''⟩ := a₉ c.2.2
    obtain rfl : i = i' := Option.some.inj (b.symm.trans b')
    rw [e.2 c.2.1, c', ← a₃.eq (hx c.1), ← c'']; exact ok)⟩) fun z ez => ?_
  have ek := (List.cons.inj (frame_same.1 (A _ _ ez.2 a₈ ((tag_of ez.1).trans (tag_of ok).symm)))).1
  have ex : p.x = x := by
    have := frame_same.1 (A _ _ lr a₇ ek)
    simp only [List.cons.injEq] at this
    exact this.2.2.2.2.1
  refine .pure' ⟨e.1, ⟨hh, length_discloseF f ez.1, fun w hw => ?_⟩, ?_⟩
  · split_ifs at hw <;> cases hw; exact ex ▸ a₃
  · have := ez.1; rw [ek, ok] at this; exact (Except.ok.inj this).symm

theorem finish_along (A : Apart L f) {s v} (h : Inv L f F hard shape s v) {j : ℕ} {job : Job St'} (hj : s.jobs[j]?.join = some job)
    {resp rogue} {hon : Prop} (ha : rogue = false → hon → Honest shape v job.tenant job.msg resp)
    (hb : rogue = false → ¬ hon → ver ∧ ∃ i, v.keys.idxOf? (some job.p.record.kref) = some i) :
    Along (Tr L f F hard ver) (fun o t => Inv L f F hard shape { o.2 with failed := false } t ∧ (hon → o.2.failed = false))
      ((s.close j).finish job resp rogue) v := by
  obtain ⟨⟨tg, kl, hh, sh, reqs, es, ne, rm, rd⟩, ko⟩ := h.jobs j job hj
  obtain ⟨y₀, hy, ag⟩ : ∃ y₀, (rogue = false → ∃ i, v.keys.idxOf? (some job.p.record.kref) = some i ∧
      y₀ = F i job.p.tag job.p.x) ∧ Tri (Tr L f F hard ver) (agree job.p.states resp) v
      (fun y t => Frame (Ids job.p.states) v t ∧ (rogue = false → y = y₀))
      fun t => Frame (Ids job.p.states) v t ∧ ¬ (rogue = false ∧ hon) := by
    cases rogue
    · by_cases c : hon
      · obtain ⟨i, a, b⟩ := ha rfl c _ _ _ _ _ rm tg es
        exact ⟨_, fun _ => ⟨i, a, rfl⟩, (agree_tri (hon := True) resp ne rd fun _ => ⟨i, a, rfl, b⟩).mono
          (fun _ _ e => ⟨e.1, fun _ => e.2 trivial⟩) fun _ e => (e.2 trivial).elim⟩
      · obtain ⟨a, i, b⟩ := hb rfl c
        exact ⟨_, fun _ => ⟨i, b, rfl⟩, (agree_ver a resp ne rd b).mono (fun _ _ e => ⟨e.1, fun _ => e.2⟩)
          fun _ e => ⟨e, fun x => c x.2⟩⟩
    · exact ⟨[], nofun, (agree_tri (hon := False) (y := []) resp ne rd nofun).mono (fun _ _ e => ⟨e.1, nofun⟩)
        fun _ e => ⟨e.1, nofun⟩⟩
  have fin : ∀ {t o l' tr lo fo fa} (l), Frame (Ids job.p.states) v t → (∀ x ∈ o, x ∈ s.opened ∨ OpenedOk f s.pw x) →
      l' = s.made ++ l → (∀ m ∈ l, MadeOk L f F hard s.pw v.keys m) → (hon → fa = false) → Inv L f F hard shape { s.close j with
        opened := o, made := l', tried := tr, lost := lo, forged := fo, failed := false } t ∧ (hon → fa = false) := by
    rintro t o _ tr lo fo fa l x a rfl b c
    exact ⟨⟨fun k m => x.keys ▸ h.secrets k m, fun k m => x.held ▸ h.keys k m, fun e m =>
      let ⟨a, m, i, p, q, r⟩ := h.cache e m; ⟨a, m, i, x.keys ▸ p, x.answers ▸ q, r⟩,
      fun o m => (a o m).elim (h.opened o) id,
      fun o m => x.keys ▸ (List.mem_append.1 m).elim (h.made o) (b o),
      fun k y e => have e := join_set e; ⟨(h.jobs k y e.2).1.congr fun n i _ => x.same n fun i' =>
        h.apart k j y job e.1 e.2 hj n i i', (h.jobs k y e.2).2.grow _⟩,
      fun k k' y y' n e e' => h.apart k k' y y' n (join_set e).2 (join_set e').2, rfl⟩, c⟩
  have op : ∀ {r : Opened}, OpenedOk f s.pw r → ∀ x ∈ s.opened ++ [r], x ∈ s.opened ∨ OpenedOk f s.pw x :=
    fun e x m => (List.mem_append.1 m).imp id fun m => by cases List.mem_singleton.1 m; exact e
  have o₀ : ∀ x ∈ s.opened ++ [], x ∈ s.opened ∨ OpenedOk f s.pw x := fun x m => .inl (by simpa using m)
  have ap := (List.append_nil s.made).symm
  obtain ⟨tenant, msg, p, secret | ⟨rec, stale⟩ | ⟨i, hidden, stale⟩⟩ := job <;> dsimp only at *
  · have t : Tri (Tr L f F hard ver) (enrolled p secret resp) v (fun a t => Frame (Ids p.states) v t ∧
        MadeOk L f F hard s.pw v.keys ⟨tenant, p.account, p.record.kref, p.tag, a, secret, rogue⟩)
        fun t => Frame (Ids p.states) v t ∧ ¬ (rogue = false ∧ hon) := by
      rw [enrolled, Waiting.rw, bind_assoc]
      refine ag.bind fun y t e => (rwL ..).step ?_
      rintro _ ⟨rfl, lr⟩
      refine (encloseL _ _ ko.2.2).step ?_
      rintro _ ⟨n, l, rfl, le⟩
      refine (Tri.lift _ fun x => (x _ (by rw [Record.bytes, put8_eq_ok.2 ⟨kl, rfl⟩]; rfl)).elim).mono fun a u x =>
        ⟨x.2 ▸ e.1, _, _, _, y, n, read_bytes x.1 hh ko.1 (by simp [length_encloseF, l, ko.2.2]), tg, ko.2.1, l, ko.2.2,
          rfl, lr, le, fun r => ?_⟩
      obtain ⟨i, a, b⟩ := hy r; exact ⟨i, a, (e.2 r).trans b⟩
    refine t.run.map ?_
    rintro (_ | r) t e
    · exact fin [] e.1 (fun _ => .inl) rfl (by simp) (fun c => by have := e.2; cases rogue <;> simp_all [Site.close, h.fine])
    · exact fin [_] e.1 (fun _ => .inl) rfl (fun _ m => List.mem_singleton.1 m ▸ e.2)
        (by simp [Site.close, h.fine, Except.isOk, Except.toBool])
  · have t : Tri (Tr L f F hard ver) (verified p stale resp) v (fun a t => Frame (Ids p.states) v t ∧ OpenedOk f s.pw a)
        (Frame (Ids p.states) v) := by
      rw [verified, Waiting.rw, bind_assoc]
      refine (ag.mono (fun _ _ e => e) fun _ e => e.1).bind fun y t e => (rwL ..).step fun _ _ =>
        (discloseL _ _ _ fun _ => e.1).step fun z ez => .pure' ⟨e.1, hh, length_discloseF f ez.1, fun x hx => ?_⟩
      split_ifs at hx <;> cases hx; exact ko
    refine t.run.map ?_
    rintro (_ | r) t e
    · exact fin [] e o₀ ap (by simp) fun _ => h.fine
    · exact fin [] e.1 (op e.2) ap (by simp) fun _ => h.fine
  · obtain ⟨m, em, rd', rfl, ac, hx⟩ := ko
    have t := own_tri A (h.made m (List.mem_of_getElem? em)) rd' tg hh ac hx stale (hon := rogue = false ∧ hon)
      (ag.mono (fun _ _ e => ⟨e.1, fun c => e.2 c.1⟩) fun _ e => e) fun r => hy r.1
    refine t.run.map ?_
    rintro (_ | r) t e
    · exact fin [] e.1 o₀ ap (by simp) (fun c => by
        have := e.2
        simp only [Site.close, h.fine, em, Option.any_some]
        revert this
        cases hidden <;> cases rogue <;> cases m.rogue <;> simp [c])
    · exact fin [] e.1 (op e.2.1) ap (by simp) (by
        simp [Site.close, h.fine, em, Except.toOption, e.2.2])

theorem Inv.grow {s v} (h : Inv L f F hard shape s v) (a b) :
    Inv L f F hard shape s { v with keys := v.keys ++ a, held := v.held ++ b } :=
  ⟨fun k m => idx_append (h.secrets k m) _, fun k m => by
      have := h.keys k m
      obtain ⟨l, -⟩ := List.getElem?_eq_some_iff.1 (Option.join_eq_some_iff.1 this)
      rwa [List.getElem?_append_left l],
    fun e m => let ⟨a, m, i, p, q⟩ := h.cache e m; ⟨a, m, i, idx_append p _, q⟩, h.opened,
    fun m hm => let ⟨r, t, x, y, n, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉⟩ := h.made m hm
      ⟨r, t, x, y, n, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, fun e => let ⟨i, b, c⟩ := a₉ e; ⟨i, idx_append b _, c⟩⟩,
    h.jobs, h.apart, h.fine⟩

theorem Inv.load {s v} (h : Inv L f F hard shape s v) (kref) (k : Option ℕ) (hk : ∀ x ∈ k, x = v.held.length) :
    Inv L f F hard shape { s with keys := s.keys ++ k.toList.map (kref, ·) }
      { v with held := v.held ++ [k.map fun _ => kref] } := by
  have g := h.grow [] [k.map fun _ => kref]
  rw [List.append_nil] at g
  refine ⟨g.1, fun x m => (List.mem_append.1 m).elim (g.2 x) fun m => ?_, g.3, g.4, g.5, g.6, g.7, g.8⟩
  cases k with
  | none => cases m
  | some k => cases List.mem_singleton.1 m; cases hk _ rfl; simp

theorem step_along [hv : Ver shape ver] (A : Apart L f) {s v} (h : Inv L f F hard shape s v) (b q) :
    Along (Tr L f F hard ver) (fun o t => Inv L f F hard shape o.2 t) (Site.step shape rates b q s) v := by
  have H := tr_local L f F hard ver
  have k₀ := Keep.rfl' v
  have en : ∀ k, Tri (Tr L f F hard ver) (enrolment shape k) v (fun n t => (n = 1 ∨ n = 2) ∧ t = v) (Keep v) := fun k =>
    (Tri.need _ fun _ => k₀).step fun _ _ => .pure' ⟨by split_ifs <;> simp, rfl⟩
  have ve : ∀ {w tenant} (_ : WebOk v tenant w) account pw record, Tri (Tr L f F hard ver) (verify shape w account pw record) v
      (fun o t => (Keep v t ∧ Started shape tenant o.1 o.2.1 t ∧ ∀ j, Ids o.2.1.states j → v.sessions.length ≤ j) ∧
        o.2.1.x = hashF f num(digestBytes) "input" [pw] ∧ o.2.1.account = account ∧
          ∀ b ∈ record, Record.read.all b = .ok o.2.1.record) (Keep v) := fun hw account pw record =>
    (H.block.hash ..).step fun dh eh =>
      Tri.step (p := fun r => r.handle.length = 32 ∧ ∀ b ∈ record, Record.read.all b = .ok r) (by
        cases record
        · exact .pure' ⟨⟨eh ▸ length_hashF f (by decide) .., by simp⟩, rfl⟩
        · exact (Tri.lift _ fun _ => k₀).mono fun _ _ e => ⟨⟨read_handle e.1, by simpa using e.1⟩, e.2⟩)
      fun r hr => (H.block.hash ..).step fun x ex => (start_tri hw _ _ hr.1 (.inl rfl)).bind fun o t e =>
        .pure' ⟨e.1, e.2.2.1.trans ex, e.2.2.2, e.2.1 ▸ hr.2⟩
  cases q <;> simp only [Site.step]
  · rintro (_ | ⟨sk, pk, kref⟩) _ ⟨rfl, hk⟩
    · have g := h.grow [none] []
      rw [List.append_nil] at g; exact g
    obtain ⟨rfl, nk⟩ := hk _ rfl
    rintro k _ ⟨rfl, hk⟩
    have g := h.grow [some kref] []
    rw [List.append_nil] at g
    replace g := g.load kref k hk
    refine ⟨fun k m => (List.mem_append.1 m).elim (g.1 k) fun m => ?_, g.2, g.3, g.4, g.5, g.6, g.7, g.8⟩
    cases List.mem_singleton.1 m
    have : v.keys.idxOf? (some kref) = none := List.idxOf?_eq_none_iff.2 nk
    rw [List.idxOf?] at this ⊢
    simp [List.findIdx?_append, this]
  · rintro k _ ⟨rfl, hk⟩; exact h.load _ k hk
  · rename_i i
    cases s.secrets[i]?
    · exact h
    · rintro _ _ rfl; exact ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩
  · split_ifs with e
    · exact h
    · have n : ∀ x, ¬ IsX f s.pw x := fun x ⟨d, m, _⟩ => e (by simp [Option.mem_def.1 m])
      have nm : ∀ m, m ∉ s.made := fun m hm => let ⟨_, _, _, _, _, _, _, a, _⟩ := h.made m hm; n _ a
      refine fun _ _ => ⟨h.1, h.2, h.3,
        fun o m => ⟨(h.4 o m).1, (h.4 o m).2.1, fun x hx => (n _ ((h.4 o m).2.2 x hx)).elim⟩,
        fun m hm => (nm m hm).elim, fun j x e => ⟨(h.6 j x e).1, ?_⟩, h.7, h.8⟩
      have := (h.6 j x e).2
      revert this
      cases x.kind
      exacts [fun a => (n _ a.2.1).elim, fun a => (n _ a).elim, fun ⟨m, a, _⟩ => (nm m (List.mem_of_getElem? a)).elim]
  · exact (send_along A h ..).mono fun _ _ e => e.1
  · refine begin_along h fun w hw => (Tri.check _ fun _ => k₀).step fun _ l => (Tri.need _ fun _ => k₀).step fun d ed =>
      Tri.map (P := fun o t => (Keep v t ∧ Started shape _ o.1 o.2.1 t ∧ ∀ j, Ids o.2.1.states j → v.sessions.length ≤ j) ∧
        KindOk f s.pw s.made _ o.2.1 (.set o.2.2)) (
      Tri.step (p := (·.length = 32)) (.pure' ⟨?_, rfl⟩) fun sec ls => (H.rand' _).step fun hd lh =>
        (en _).step fun n hn => (H.block.hash ..).step fun x ex => (start_tri hw _ _ lh hn).bind fun o t e =>
          .pure' ⟨e.1, e.2.1 ▸ hw.ok, e.2.2.1 ▸ ⟨d, ed, ex⟩, ls⟩) fun _ _ e => e
    simp only [decide_eq_true_eq] at l; split_ifs; exacts [l.2, l.1]
  · exact begin_along h fun w hw => (Tri.need _ fun _ => k₀).step fun d ed =>
      (ve hw ..).map fun o t e => ⟨e.1, d, ed, e.2.1⟩
  · exact begin_along h fun w hw => (Tri.need _ fun _ => k₀).step fun o eo =>
      have ho := h.opened o (List.mem_of_getElem? eo)
      Tri.map (P := fun o t => (Keep v t ∧ Started shape _ o.1 o.2.1 t ∧ ∀ j, Ids o.2.1.states j → v.sessions.length ≤ j) ∧
        KindOk f s.pw s.made _ o.2.1 (.set o.2.2)) (
      (en _).step fun n hn => (Tri.need _ fun _ => k₀).step fun x ex => (start_tri hw _ _ ho.1 hn).bind fun o t e =>
        .pure' ⟨e.1, e.2.1 ▸ hw.ok, e.2.2.1 ▸ ho.2.2 x ex, ho.2.1⟩) fun _ _ e => e
  · rename_i i g
    cases em : s.made[i]? with
    | none => exact h
    | some m =>
      exact begin_along h fun w hw => (Tri.need _ fun _ => k₀).step fun d ed =>
        (ve hw ..).map fun o t e => ⟨e.1, m, em, e.2.2.2 _ rfl, rfl, e.2.2.1, fun x => ⟨d, ed, by
          cases g; exacts [e.2.1, by cases x]⟩⟩
  · rename_i j _
    cases e : s.jobs[j]?.join
    · exact h
    refine (send_along A h ..).bind fun ⟨r, s'⟩ t x => ?_
    cases r
    · exact x.1
    · exact (finish_along A x.1 (x.2.1 ▸ e) (hon := True) (fun _ _ => x.2.2 _ rfl) fun _ n => (n trivial).elim).map
        fun _ _ ⟨g, z⟩ => ⟨g.1, g.2, g.3, g.4, g.5, g.6, g.7, z trivial⟩
  · rename_i j _
    cases e : s.jobs[j]?.join
    · exact h
    simp only [Option.elim]
    split_ifs with c
    swap; · exact h
    refine (finish_along A h e (hon := False) (fun _ => nofun) fun n _ => ?_).map
      fun _ _ ⟨g, _⟩ => ⟨g.1, g.2, g.3, g.4, g.5, g.6, g.7, h.fine⟩
    obtain ⟨⟨sh, es, ev⟩, k, m, ek⟩ := Site.of_bends c n
    exact ⟨hv.out _ _ es ev, _, ek ▸ h.secrets k m⟩
  · rename_i i
    cases s.made[i]?
    exacts [h, ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩]

end Sylvanite.Pw.Raid.Clash
