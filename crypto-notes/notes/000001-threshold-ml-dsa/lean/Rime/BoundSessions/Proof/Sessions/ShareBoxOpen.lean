import Rime.BoundSessions.Proof.Sessions.ShareBoxRel
import Rime.BoundSessions.Proof.Sessions.ShareInv
open Rime.BoundSessions.Masked
noncomputable section
namespace Rime.BoundSessions.Share.Box
open Classical Finset Function Shared.Games Common
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
variable {ρ : Row} {W : World ρ.n} {g : Table ρ W} {s : State ρ W} {a : Above ρ W} {t : BS ρ W} {G : Group (Gs ρ W)}
  {i : Fin ρ.n} {c : Session ρ W}
structure Good (s : State ρ W) (i : Fin ρ.n) (c : Session ρ W) : Prop where
  unsigned : ∀ h, ¬ Signed s.kept h c.ssid
  first : ¬ Opened s.kept i c.ssid
  same : ∀ h a' c', (h, a', c') ∈ s.kept.opened → c'.ssid = c.ssid →
    c'.S = c.S ∧ c'.mu = c.mu ∧ c'.sum = c.sum ∧ ∀ k ∈ c'.S.1, c'.commits k = c.commits k
theorem good {s' : State ρ W} {b : Tok ρ} (h : Under g G s) (h' : Under g G s') (A : s'.kept.Apart)
    (opened : s'.kept.opened = (i, b, c) :: s.kept.opened) (log : ∀ e ∈ s.kept.log, e ∈ s'.kept.log) : Good s i c := by
  have new : (i, b, c) ∈ s'.kept.opened := opened ▸ List.mem_cons_self
  have old {x} (m : x ∈ s.kept.opened) : x ∈ s'.kept.opened := opened ▸ List.mem_cons_of_mem _ m
  have apart {j c'} (m : (j, b, c') ∈ s.kept.opened) : False := by
    have := h'.openedOnce
    rw [opened, List.map_cons, List.nodup_cons] at this
    exact this.1 (List.mem_map.2 ⟨_, m, rfl⟩)
  obtain ⟨tok, -, hi, -, cm, -⟩ := h'.opened i b c new
  refine ⟨?_, ?_, fun j a' c' m e => h'.content A (old m) new e⟩
  · rintro j ⟨a', c', o, m, e⟩
    obtain ⟨m', -, src⟩ := h.signed j a' c' o m
    obtain ⟨hS, -, -, hc⟩ := h'.content A (old m') new e
    rcases src i (hS ▸ hi) with ⟨a'', c'', m'', e', -⟩ | ⟨sd, m'', -⟩
    · obtain ⟨-, rfl, -⟩ := h'.token A (old m'') new (e'.trans ((hc i (hS ▸ hi)).trans cm))
      exact apart m''
    · cases A _ (log _ m'') _ tok ((hc i (hS ▸ hi)).trans cm)
  · rintro ⟨a', c', m, e⟩
    obtain ⟨rfl, -⟩ := h'.once A (old m) new e
    exact apart m
structure Found (g : Table ρ W) (G : Group (Gs ρ W)) (s : State ρ W) (a : Above ρ W) (t : BS ρ W) (i : Fin ρ.n) (c : Session ρ W)
    (n : ℕ) (es : List (Entry ρ W)) (bs : List (Sums.Content ρ W)) (e : Entry ρ W) (b : Sums.Content ρ W) : Prop where
  length : bs.length = es.length
  once : (es.map (·.ct)).Nodup
  cover : ∀ ct ∈ a.entries.map (·.ct), ct ∈ es.map (·.ct)
  entry : es[n]? = some e
  content : bs[n]? = some b
  ct : e.ct = c.ssid
  others : ∀ m ≠ n, ∀ e' b', es[m]? = some e' → bs[m]? = some b' → Both g G s t e' b'
  S : b.S = c.S
  mu : b.mu.bytes = c.mu
  x : b.x i = none
  spoilt : b.spoilt = false
  flags : ∀ h, b.flags h = none
  opened : ∀ h a' c', (h, a', c') ∈ s.kept.opened → c'.ssid = c.ssid → b.x h = some a'.x ∧ e.pads h = a'.sw - highs G.A a'.x
  bound : ∀ h, (b.x h).isSome → Opened s.kept h c.ssid
theorem ready_old (tie : Tie g s a t) (hG : s.base.group = some G) (good : Good s i c) (h : a.find c.ssid < a.entries.length) :
    ∃ b, Found g G s a t i c (a.find c.ssid) a.entries t.contents (a.entries.getD (a.find c.ssid) ⟨c.ssid, 0, 0⟩) b := by
  have h' : a.find c.ssid < t.contents.length := tie.length ▸ h
  have he : a.entries[a.find c.ssid]? = some (a.entries.getD (a.find c.ssid) ⟨c.ssid, 0, 0⟩) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  have ect : (a.entries.getD (a.find c.ssid) ⟨c.ssid, 0, 0⟩).ct = c.ssid := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    exact of_decide_eq_true (List.findIdx_getElem (w := h))
  have both := tie.both G hG _ _ _ he (List.getElem?_eq_getElem h')
  obtain ⟨j, a', c', o, e⟩ := both.made
  obtain ⟨hS, hmu, -⟩ := both.opened j a' c' o e
  obtain ⟨hS', hmu', -⟩ := good.same j a' c' o (e.trans ect)
  refine ⟨_, tie.length, tie.once, fun _ => id, he, List.getElem?_eq_getElem h', ect, fun m _ => tie.both G hG m, hS.trans hS',
    hmu.trans hmu', ?_, ?_, fun k => ?_, fun k a' c' o e => (both.opened k a' c' o (e.trans ect.symm)).2.2, fun k m => ect ▸ both.bound k m⟩
  · exact Option.not_isSome_iff_eq_none.1 fun m => good.first (ect ▸ both.bound i m)
  · exact Bool.eq_false_iff.2 fun m => (both.spoilt m).elim fun k m => good.unsigned k (ect ▸ m)
  · exact Option.not_isSome_iff_eq_none.1 fun m => good.unsigned k (ect ▸ both.flags k m)
theorem bytes_toDig {mu : Bytes} (h : mu.length = 64) : (toDig mu).bytes = mu := by
  refine List.ext_getElem (by rw [B.bytes, List.length_ofFn, h]) fun n h1 h2 => ?_
  simp only [B.bytes, toDig, List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
theorem not_mem_entries {ct : Dig} (h : ¬ a.find ct < a.entries.length) : ct ∉ a.entries.map (·.ct) := fun m => by
  obtain ⟨e, m', rfl⟩ := List.mem_map.1 m
  exact h (List.findIdx_lt_length_of_exists ⟨e, m', by simp⟩)
theorem ready_new (tie : Tie g s a t) (hG : s.base.group = some G) (h : ¬ a.find c.ssid < a.entries.length) (mu : c.mu.length = 64) :
    Found g G s a t i c (a.find c.ssid) (a.entries ++ [⟨c.ssid, 0, 0⟩])
      (t.contents ++ [⟨c.S, toDig c.mu, fun _ => none, none, false, fun _ => none⟩])
      ((a.entries ++ [(⟨c.ssid, 0, 0⟩ : Entry ρ W)]).getD (a.find c.ssid) ⟨c.ssid, 0, 0⟩) ⟨c.S, toDig c.mu, fun _ => none, none, false, fun _ => none⟩ := by
  have n : a.find c.ssid = a.entries.length := le_antisymm List.findIdx_le_length (not_lt.1 h)
  have no := not_mem_entries h
  have e : (a.entries ++ [(⟨c.ssid, 0, 0⟩ : Entry ρ W)]).getD (a.find c.ssid) ⟨c.ssid, 0, 0⟩ = ⟨c.ssid, 0, 0⟩ := by simp [n]
  rw [e, n]
  refine ⟨by simp [tie.length], ?_, fun _ m => by simp only [List.map_append, List.mem_append, m, true_or], by simp,
    by simp [← tie.length], rfl, fun m hm e' b' he hb => ?_, rfl, bytes_toDig mu, rfl, rfl, fun _ => rfl,
    fun k a' c' o e => absurd (tie.cover k _ ⟨a', c', o, e⟩) no, fun k m => by cases m⟩
  · rw [List.map_append, List.nodup_append]
    exact ⟨tie.once, by simp, fun x m y m' e => no (by simp at m'; rwa [← m', ← e])⟩
  · have l : m < a.entries.length := by
      have := (List.getElem?_eq_some_iff.1 he).1
      simp only [List.length_append, List.length_singleton] at this; omega
    rw [List.getElem?_append_left l] at he
    rw [List.getElem?_append_left (tie.length ▸ l)] at hb
    exact tie.both G hG m e' b' he hb
theorem room_start (inv : Inv g s) (tie : Tie g s a t) (hG : s.base.group = some G) {ct : Dig} (h : ¬ a.find ct < a.entries.length)
    {free} (r : (roomOf s.base G.gid free).bind ct) : t.contents.length < W.qS ∧ ∀ k ∉ W.C, (t.shares k).isSome := by
  obtain ⟨-, -, -, all, u⟩ := inv.named G hG
  refine ⟨?_, fun k hk => by rw [(tie.shares k).1, Option.isSome_map]; exact all k hk⟩
  have e : under (G := Gs ρ W) (s.base.log.map (G.gid, ·)) G.gid = s.base.log := by
    simp [under, List.filter_map, comp_def]
  have mem (x : Dig) : x ∈ sessionIds s.base.log ↔ ∃ k S msg, (k, Note.bind S x msg) ∈ s.base.log := by
    simp only [sessionIds, List.mem_toFinset, List.mem_filterMap]
    constructor
    · rintro ⟨⟨k, _ | _ | ⟨S, y, msg⟩ | _⟩, m, e⟩ <;> cases e
      exact ⟨k, S, msg, m⟩
    · rintro ⟨k, S, msg, m⟩; exact ⟨_, m, rfl⟩
  simp only [roomOf, room, e, decide_eq_true_eq] at r
  rcases r with r | r
  · obtain ⟨k, S, msg, m⟩ := (mem ct).1 r
    obtain ⟨a', c', o, -, e, -⟩ := u.bind k S ct msg m
    exact absurd (tie.cover k ct ⟨a', c', o, e⟩) (not_mem_entries h)
  · refine lt_of_le_of_lt ?_ r
    rw [tie.length, ← List.length_map (·.ct), ← List.toFinset_card_of_nodup tie.once]
    refine card_le_card fun x m => ?_
    obtain ⟨e, m', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 m)
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 m'
    obtain ⟨k, a', c', o, e⟩ := (tie.both G hG n _ _ (List.getElem?_eq_getElem hn) (List.getElem?_eq_getElem (tie.length ▸ hn))).made
    obtain ⟨-, -, -, -, -, -, msg, note, -⟩ := u.opened k a' c' o
    exact (mem _).2 ⟨k, _, msg, e ▸ note⟩
end Rime.BoundSessions.Share.Box
