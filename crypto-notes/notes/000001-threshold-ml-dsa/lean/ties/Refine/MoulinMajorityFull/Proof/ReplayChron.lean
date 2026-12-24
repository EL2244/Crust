import Refine.MoulinMajorityFull.Proof.ReplayForm
import MoulinMajority.Proof.CallFormAll
import MoulinMajority.Proof.CallWalkShow
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Again
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.ByteBlame (taking)
open MoulinMajority.ByteBlame.Road (Batch Fitted WordFits gots csOf' psOf)
variable {G : Setup} {X : Tables} {l l₀ l' : Link G} {t : MoulinMajority.Task G} {h : ByteBlame.RoundLog G} {p : PreCommit G (PrepResult G)} {n : ℕ}

def sidV (X : Tables) (l : Link G) (c : Bytes) : Bytes :=
  if l.n = 0 then X.hashed "rid" (l.parts ++ l.task.partyList.map (cutCommon l c).bytes) else l.sid
def midV (X : Tables) (l : Link G) (c : Bytes) : Link G :=
  { l with sid := sidV X l c, n := l.n + 1, digest := X.hashed "view" [if l.n = 0 then sidV X l c else l.digest, c] }
def heardV (X : Tables) (l : Link G) (c : Bytes) : Broadcast G := (midV X l c).common (cutCommon l c) ⟨fun _ => [], [], [], [], []⟩
  (if l.n + 1 = 3 then X.gOf "audit" [sidV X l c, (cutCommon l c).word] else 0) c
def nextV (X : Tables) (l : Link G) (c : Bytes) : Link G := { midV X l c with
  ditherSalt := if l.n + 1 = 2 then (cutCommon l c).word else l.ditherSalt, audited := if l.n + 1 = 3 then (heardV X l c).audited else l.audited }
theorem cut_common (hb : Batch l.task) {m word g} (hm : Fitted l m) (w : WordFits l word) :
    cutCommon l (ByteBlame.formReply l m word g).common = ⟨csOf' l m word, []⟩ := by
  obtain ⟨a, c⟩ := Road.cut_zip _ (fun x : MoulinMajority.Field G × Option (Party G) × Form × ℕ => x.2.2) (fun x => (x.1, x.2.1))
    (Road.cs_fit hb hm w)
  simp only [cutCommon, Road.cs_keys' (m := m) (word := word), Road.common_eq, a, Option.getD_some, c, csOf']
theorem taking_eq (hb : Batch l.task) {m word g r x} (hm : Fitted l m) (w : WordFits l word)
    (e : Evals X (taking l (ByteBlame.formReply l m word g)) (l', r, x)) :
    l' = nextV X l (ByteBlame.formReply l m word g).common ∧ r = heardV X l (ByteBlame.formReply l m word g).common := by
  have ite {α β : Type} {c : Prop} [Decidable c] {p q : ByteBlame.Coordinator G α} {f : α → ByteBlame.Coordinator G β} {a a' y} (h : Evals X p a)
      (h' : Evals X q a') (u : Evals X (f (if c then a else a')) y) : Evals X (if c then p >>= f else q >>= f) y := by
    split_ifs at u ⊢
    exacts [h.bind u, h'.bind u]
  have : Evals X (taking l (ByteBlame.formReply l m word g)) (nextV X l (ByteBlame.formReply l m word g).common,
      heardV X l (ByteBlame.formReply l m word g).common, ⟨csOf' l m word, psOf l m g l.party⟩) := by
    unfold taking nextV heardV midV sidV
    rw [Road.cut_formed hb hm w (l' := l) rfl rfl, cut_common hb hm w]
    exact ite (evals_hashAt _ _) (evals_pure _) ((evals_hashAt _ _).bind (ite (evals_gAt _ _) (evals_pure _) (evals_pure _)))
  have := e.unique this
  exact ⟨congrArg (·.1) this, congrArg (·.2.1) this⟩

structure Flew (X : Tables) (e : Road.Flown G) : Prop where
  (fitted : Fitted e.1 e.2.1)
  (word : ∃ w g, WordFits e.1 w ∧ e.2.2.1 = ByteBlame.formReply e.1 e.2.1 w g ∧
    (e.1.n = 1 → g = fun d j => Packed.outputs e.1.task fun i => ((e.2.1 i).body e.1.task i).deal d j)) (heard : e.2.2.2 = heardV X e.1 e.2.2.1.common)
def sidAt (X : Tables) (h : ByteBlame.RoundLog G) : Bytes := h[0]?.elim [] fun e => sidV X e.1 e.2.2.1.common
def nuAt (h : ByteBlame.RoundLog G) : Bytes := h[1]?.elim [] fun e => (cutCommon e.1 e.2.2.1.common).word
def auditedAt (h : ByteBlame.RoundLog G) : Finset ℕ := h[2]?.elim ∅ (·.2.2.2.audited)
structure After (X : Tables) (t : MoulinMajority.Task G) (parts : List Bytes) (h : ByteBlame.RoundLog G) (l : Link G) : Prop where
  (t : l.task = t) (parts : l.parts = parts) (n : l.n = h.length) (attempts : l.attempts = 0) (last : l.last = {})
  (sid : l.sid = sidAt X h) (nu : l.ditherSalt = nuAt h) (audited : l.audited = auditedAt h)
variable {i : Party G} {parts : List Bytes} (hb : Batch t) (c : Chronicle X { bareLink t 0 i with parts := parts } h l p)
include hb c
theorem _root_.Refine.MoulinMajorityFull.Coordinator.Chronicle.after : After X t parts h l ∧ p = (t.plan.party t i).after (gots h) := by
  induction c with
  | start => exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, (PartySteps.st_after_nil _).symm⟩
  | @step h l s k m word l' r x _ hm w e ih =>
    obtain ⟨a, ih⟩ := ih
    obtain ⟨rfl, rfl⟩ := taking_eq (a.t ▸ hb) hm w e
    have n := a.n
    refine ⟨⟨a.t, a.parts, by simp [nextV, midV, n], a.attempts, a.last, ?_, ?_, ?_⟩, ?_⟩
    · rcases h with _ | ⟨y, h⟩
      · rfl
      · exact (if_neg (by rw [n]; simp)).trans a.sid
    · rcases h with _ | ⟨y, _ | ⟨y', h⟩⟩
      · exact (if_neg (by rw [n]; simp)).trans a.nu
      · exact if_pos (by rw [n]; rfl)
      · exact (if_neg (by rw [n]; simp)).trans a.nu
    · rcases h with _ | ⟨y, _ | ⟨y', _ | ⟨y'', h⟩⟩⟩
      · exact (if_neg (by rw [n]; simp)).trans a.audited
      · exact (if_neg (by rw [n]; simp)).trans a.audited
      · exact if_pos (by rw [n]; rfl)
      · exact (if_neg (by rw [n]; simp)).trans a.audited
    · rw [Road.gots_append, PartySteps.after_append_st, ← ih]
      exact (PartySteps.st_after_nil _).symm
theorem _root_.Refine.MoulinMajorityFull.Coordinator.Chronicle.each {e} (u : h[n]? = some e) : Flew X e ∧ After X t parts (h.take n) e.1 ∧ After X t parts (h.take (n + 1)) (nextV X e.1 e.2.2.1.common) ∧
    ∃ s k, (t.plan.party t i).after (gots (h.take n)) = .send s k := by
  induction c with
  | start => cases u
  | @step h l s k m word l' r x c hm w v ih =>
    by_cases lt : n < h.length
    · rw [List.getElem?_append_left lt] at u
      rw [List.take_append_of_le_length lt.le, List.take_append_of_le_length lt]
      exact ih u
    · have len := (List.getElem?_eq_some_iff.1 u).1
      obtain rfl : n = h.length := by simp at len; omega
      simp only [List.getElem?_concat_length, Option.some.injEq] at u
      subst u
      have a := c.after hb; have a' := (Chronicle.step c hm w v).after hb
      obtain ⟨rfl, rfl⟩ := taking_eq (a.1.t ▸ hb) hm w v
      rw [List.take_left' rfl, List.take_of_length_le (by simp)]
      exact ⟨⟨hm, ⟨word, _, w, rfl, fun z => funext fun d => funext fun j => if_pos (congrArg (· + 1) z)⟩, rfl⟩, a.1, a'.1, s, k, a.2.symm⟩
theorem _root_.Refine.MoulinMajorityFull.Coordinator.Chronicle.view {e} (u : h[n]? = some e) : ∃ w, WordFits e.1 w ∧ e.2.2.1 = Road.viewOf e.1 (h.take n) e.2.1 w := by
  induction c with
  | start => cases u
  | @step h l s k m word l' r x c hm w v ih =>
    by_cases lt : n < h.length
    · rw [List.getElem?_append_left lt] at u
      rw [List.take_append_of_le_length lt.le]
      exact ih u
    · have len := (List.getElem?_eq_some_iff.1 u).1
      obtain rfl : n = h.length := by simp at len; omega
      simp only [List.getElem?_concat_length, Option.some.injEq] at u
      subst u
      rw [List.take_left' rfl]
      exact ⟨word, w, rfl⟩
theorem _root_.Refine.MoulinMajorityFull.Coordinator.Chronicle.last : (h = [] → l.digest = []) ∧ ∀ e ∈ h[h.length - 1]?, l = nextV X e.1 e.2.2.1.common := by
  cases c with
  | start => exact ⟨fun _ => rfl, nofun⟩
  | step c hm w v =>
    refine ⟨by simp, fun e u => ?_⟩
    rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, List.getElem?_concat_length] at u
    cases u
    exact (taking_eq ((c.after hb).1.t ▸ hb) hm w v).1
theorem _root_.Refine.MoulinMajorityFull.Coordinator.Chronicle.first {e} (u : h[0]? = some e) : e.1.digest = [] := by
  induction c with
  | start => cases u
  | @step h l s k m word l' r x c hm w v ih =>
    rcases h with _ | ⟨y, h⟩
    · cases u; exact (c.last hb).1 rfl
    · exact ih u
theorem _root_.Refine.MoulinMajorityFull.Coordinator.Chronicle.next {e e'} (u : h[n]? = some e) (u' : h[n + 1]? = some e') : e'.1 = nextV X e.1 e.2.2.1.common := by
  induction c with
  | start => cases u
  | @step h l s k m word l' r x c hm w v ih =>
    have len := (List.getElem?_eq_some_iff.1 u').1
    simp only [List.length_append, List.length_singleton] at len
    rw [List.getElem?_append_left (by omega)] at u
    by_cases lt : n + 1 < h.length
    · exact ih u (by rwa [List.getElem?_append_left lt] at u')
    · rw [show n + 1 = h.length by omega, List.getElem?_concat_length] at u'
      cases u'
      exact (c.last hb).2 e (by rwa [show h.length - 1 = n by omega])
theorem _root_.Refine.MoulinMajorityFull.Coordinator.Chronicle.nonces {e} (u : h[0]? = some e) : e.2.2.1.common = (t.partyList.map (Road.nonceAt h)).flatten ∧
    ∀ j ∈ t.partyList, (Road.nonceAt h j).length = 64 ∧ (cutCommon e.1 e.2.2.1.common).bytes j = Road.nonceAt h j := by
  obtain ⟨F, A, -⟩ := c.each hb u
  obtain ⟨w, g, w1, w2, -⟩ := F.word
  have b' : Batch e.1.task := A.t ▸ hb
  have fs : e.1.fields = [.nonces, .octets (t.rounders.sort (· ≤ ·))] := by
    rw [fields_of A.attempts, A.n, A.t]; obtain ⟨S, key, K, rfl⟩ | ⟨S, key, K, k, w, rfl⟩ := kinds hb <;> rfl
  have at' (j) : (Road.atN e.2.1 j 0).headD [] = Road.nonceAt h j := by
    rw [Road.nonceAt, u, Road.atN, Option.elim_some]; cases (e.2.1 j)[0]? <;> rfl
  refine ⟨?_, fun j hj => ?_⟩
  · rw [w2, Road.common_eq, fs]
    simp [Road.csAt, Field.senders, A.t, hb.news, ← funext at', Function.comp_def]
  · have se : j ∈ (Field.nonces (G := G)).senders e.1.task := by simp [Field.senders, A.t, hj]
    have m : (Field.nonces, 0) ∈ e.1.fields.zipIdx := by simp [fs]
    have fi := Road.at_fits b' F.fitted m se
    rw [show sentForm e.1 j .nonces = [([], 64)] from if_neg (not_not.2 se)] at fi
    obtain ⟨y, hy⟩ := Road.listed_some (m := e.2.1) (word := w) (ps := []) (List.fst_mem_of_mem_zipIdx m) trivial se
    obtain ⟨q, a, -, -, rfl⟩ := Road.listed_spec hy
    obtain rfl : q = 0 := by simpa [fs] using a
    rw [w2, cut_common b' F.fitted w1, Cut.bytes, hy, ← at']
    refine ⟨?_, rfl⟩
    generalize Road.atN e.2.1 j 0 = x at fi
    cases fi with | cons v _ => exact v.bytes
theorem nonce_length {e j} (hj : j ∈ t.parties) (u : h[0]? = some e) : (Road.nonceAt h j).length = 64 :=
  ((c.nonces hb u).2 j (Linking.Keep.mem_olds.2 hj)).1
theorem nu_ne (two : 2 ≤ h.length) : nuAt h ≠ [] := by
  obtain ⟨e, u⟩ : ∃ g, h[1]? = some g := ⟨_, List.getElem?_eq_getElem two⟩
  obtain ⟨F, A, -⟩ := c.each hb u
  obtain ⟨w, g, w1, w2, -⟩ := F.word
  have b' : Batch e.1.task := A.t ▸ hb
  have fs : e.1.fields = [.deal false, .deal true, .octets t.partyList, .word 64] ∨ e.1.fields = [.packed 2, .octets t.partyList, .word 64] := by
    rw [fields_of A.attempts, A.n, A.t, List.length_take, min_eq_left (by omega)]
    obtain ⟨S, key, K, rfl⟩ | ⟨S, key, K, k, w, rfl⟩ := kinds hb
    exacts [.inl rfl, .inr rfl]
  have := w1.1 64 (by rcases fs with fs | fs <;> simp [fs])
  rw [nuAt, u, Option.elim, w2, cut_common b' F.fitted w1]
  rcases fs with fs | fs
  all_goals
    simp only [Cut.word, Cut.find, csOf', fs, Road.csAt, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil,
      List.nil_append, List.append_nil, List.map_cons, List.map_nil, List.findSome?_cons, Option.map_some, Option.elim]
    rintro rfl; cases this
end Refine.MoulinMajorityFull.Coordinator.Again
