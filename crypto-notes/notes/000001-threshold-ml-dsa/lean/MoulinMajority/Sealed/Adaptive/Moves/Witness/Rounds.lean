import MoulinMajority.Sealed.Adaptive.Moves.Witness.Acting
import MoulinMajority.Sealed.Adaptive.Moves.Witness.Forms
/-! # A party takes the replies of a key run -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
open Classical Finset Common Common.Threshold
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {T : Site} {K : MoulinMajority.Kem} {o : Tables G} {i j : Party G} {h x : Party G → Dig} {t : Task G} {y : List Bytes} {p d : ℕ} {rid th : Dig}
  {g : (z : Ora) → z.Ans} {A : Table G} {v u : Party G → Vals} {key : KeyInfo} {b : ℕ → Party G → Message G} {P : ℕ → Party G → Memory G → Prop}
  {mac : Party G → Party G → Dig → Tagged → Mac} {mark : Party G → Party G → Dig → Mark} {κ : Ring G} {a : (x : Wish G) → x.Ans}

theorem eval_old (κ : Ring G) (x : Want G) : eval a (old κ (want x)) = a (.old κ x) := rfl
theorem eval_wish (x : Wish G) : eval a (wish x) = a x := rfl
theorem ev_ite {α β : Type} {c : Prop} {e : Decidable c} {p q : Acts G α} {f : α → Acts G β} {v} (h : eval a (@ite _ c e p q) = v) :
    eval a (@ite _ c e (p >>= f) (q >>= f)) = eval a (f v) := by subst h; split_ifs <;> exact eval_bind ..
theorem Hashes.view' (hh : Hashes o a) {l : Listing G} (c : l.common.length < 2 ^ 64) (c' : l.row.length ≤ 256) (κ th r f) :
    a (.old κ (.hash (.view th r ⟨f, l.common, l.row⟩))) = lead o 64 (hashIn "view" [List.ofFn th, l.common, l.row.flatMap List.ofFn]) := hh.view κ th r ⟨f, l.common, l.row⟩ c c'
/-- The desk after process p has gone to s and has stored z. -/
def Desk.put (e : Desk G) (p : ℕ) (s : Seat G) (z : Option (Record G)) : Desk G :=
  { e with named := e.named ++ (z.map (List.ofFn s.proc.th, ·)).toList, procs := update e.procs p (some s) }
theorem feed_at {e : Desk G} {s s' : Seat G} (hs : e.procs p = some s) (ar : e.armed = []) {c x w z} (rd : s.reads (gear K G) i c = pure x)
    (tk : eval a (s.take (gear K G) i [] x) = some (w, s', z)) (dp : s'.proc.depth ≠ 0) : let e' := Desk.put e p { s' with proc.age := s.proc.age + 1 } z
    eval a (e.step (gear K G) i (.inr (.feed p c))) = ({ word := printed i (formOf (gear K G)) (e'.face p c) (e'.byPlace i p w), mark := some (s'.proc.t, s'.proc.rid, s.proc.age),
                                                         stored := z.map (·.1), name := z.elim [] fun _ => List.ofFn s'.proc.th }, e') := by
  simp only [Desk.step, Desk.give, hs, Option.elim, eval_bind, rd, ar, tk, eval_pure, if_neg dp, Desk.put]
variable (t rid P) in
/-- The process s of party i stands on the hash th after d replies. -/
structure Sits (v : Vals) (κ : Ring G) (d : ℕ) (th : Dig) (i : Party G) (s : Seat G) : Prop where
  (task : s.proc.t = t) (rid : s.proc.rid = rid) (th : s.proc.th = th) (age : s.proc.age = d) (len : s.proc.past.length + 1 = d) (mem : P d i s.proc.memory)
  (ring : s.ring = κ) (share : s.share = v) (live : i ∈ tagging t (d + 1) → s.proc.live = true)
theorem Sits.depth (co : Course t rid g A v key u b P) {w s} (h : Sits t rid P w κ d th i s) : s.proc.depth = d := by
  rw [Proc.depth, if_pos (co.shows _ _ _ h.mem).1, h.len]
/-- A public part of a run with d replies. -/
def plainFace (t : Task G) (d : ℕ) : Face G := { task := t, past := List.replicate d {} }
theorem said_plain (co : Course t rid g A v key u b P) {m} (h : P d i m) (j e) : (gear K G).said (faceOf m 0) j e = (gear K G).said (plainFace t d) j e :=
  let ⟨_, _, _, f₁, f₂, f₃, _⟩ := co.shows _ _ _ h
  said_congr f₁ (f₂.trans List.length_replicate.symm) f₃ (fun r m => by rw [List.eq_of_mem_replicate (show r ∈ List.replicate d {} from m)]) j e
variable (K t b mac) in
/-- The tags τ of party j on its message after d replies. -/
def Tags (d : ℕ) (th : Dig) (j : Party G) (τ : Party G → Mac) : Prop :=
  j ∈ echoAt t d → ∀ i ∈ (everyone t).erase j, τ i = mac j i th ((gear K G).said (plainFace t d) j ((b d j).entry i))
def Ends (t : Task G) (i : Party G) (d : ℕ) : Prop := t matches .reshare .. ∧ i ∉ t.receivers ∧ d = 5
theorem last_iff (k : Kind t) (mi : i ∈ tagging t d) : Ends t i d ↔ i ∉ tagging t (d + 1) := by
  unfold Ends
  obtain rfl | ⟨key, -, rfl⟩ := k
  · simp only [tagging, taggers] at mi ⊢; split_ifs at mi ⊢ <;> simp_all [Task.signers]
  · simp only [tagging] at mi ⊢; split_ifs at mi ⊢ <;> simp_all <;> omega

/-- The reply to round 1. -/
theorem greet_take (hG : Ready G) (k : Kind t) (co : Course t rid g A v key u b P) (mi : i ∈ everyone t) {st : Store G} {κ₀ : Ring G} (hh : Hashes o a)
    (hr : Hears o i t rid A mac mark (ringAfter K o i h x t y κ₀) a) (short : y.length ≤ 9 ∧ (∀ u ∈ y, u.length ≤ 300) ∧ y.getLast? = some (text "sealed"))
    (cx : eval a (contextOf t y) = (nameOf K t o h x y i i).1.cx) {ν cts list own}
    (c₁ : (gear K G).cts (bare t) i own = some cts) (c₂ : ∀ j ∈ mates i t, cts j = (capsule K t o h x y j i).1) (c₃ : list i = list.row.getD ((placed t (everyone t)).idxOf i) 0)
    (c₄ : list i = lead o 64 (xofIn "private" [own])) (c₅ : own.length < 2 ^ 64) (c₆ : ν i = nonceOf T K o i t y st) (c₇ : list.common.length < 2 ^ 64) (c₈ : list.row.length ≤ 256)
    (e : rid = lead o 64 (hashIn "rid" (y ++ ((placed t (everyone t)).map ν).map List.ofFn)))
    (e' : th = lead o 64 (hashIn "view" [List.ofFn rid, list.common, list.row.flatMap List.ofFn])) :
    ∃ s, eval a ((seatZero T K o i h x t y st (v i) κ₀).take (gear K G) i [] (.greet ν cts list own)) = some (.deal (b 1 i) [] [], s, none) ∧
      Sits t rid P (v i) (ringAfter K o i h x t y κ₀) 1 th i { s with proc.age := 1 } := by
  have ring : (⟨fun j => if j ∈ mates i t then some (if i < j then (⟨eval a (contextOf t y), t.committee, target t⟩, only (mates i t) (fun j => (capsule K t o h x y i j).1) j, cts j) else
      (⟨eval a (contextOf t y), t.committee, target t⟩, cts j, only (mates i t) (fun j => (capsule K t o h x y i j).1) j)) else κ₀ j, κ₀.new⟩ : Ring G) = ringAfter K o i h x t y κ₀ := by
    refine congrArg (Ring.mk · _) (funext fun j => ite_congr rfl (fun m => congrArg some ?_) fun _ => rfl)
    rw [cx, only, if_pos m, c₂ j m]; unfold nameOf; by_cases c : i < j <;> simp only [c, if_true, if_false]
  let s₁ : Seat G := ⟨{ (seatZero T K o i h x t y st (v i) κ₀).proc with rid := rid, first := th, th := th }, ringAfter K o i h x t y κ₀, v i, (seatZero T K o i h x t y st (v i) κ₀).sent⟩
  obtain ⟨w, m, ev, pm⟩ := co.first i mi (fun z => eval a (s₁.needs (gear K G) i th z)) fun j out => hr.flow j out
  refine ⟨{ s₁ with proc.memory := m }, ?_, rfl, rfl, rfl, rfl, rfl, pm, rfl, rfl, fun _ => rfl⟩
  unfold Seat.take; dsimp only
  rw [if_pos ⟨rfl, rfl, by obtain rfl | ⟨_, -, rfl⟩ := k <;> exact Bool.false_ne_true, c₁, c₃.symm⟩, Seat.greet, eval_bind, eval_wish, hh.cts _ c₅, if_neg (by simp [c₄, c₆, seatZero]), eval_bind, eval_old,
    hh.rid _ _ _ short.1 short.2.1 short.2.2 ((List.length_map ..).trans_le ((places_le hG k).1.trans_le (places_le hG k).2.1)), eval_bind, eval_old,
    hh.view' c₇ c₈, eval_bind]
  dsimp only
  rw [eval_bind, eval_via]
  dsimp only [seatZero] at ring ⊢
  rw [← e, ← e']
  erw [ring, ev]
  rfl
/-- A later reply: the tests pass, and the inner step is that of the course. -/
theorem reply_take (hG : Ready G) (k : Kind t) (co : Course t rid g A v key u b P) (ora : ∀ z, o (.inl z) = g z) (pos : 1 ≤ d) (le' : d ≤ lastOf t) (mi : i ∈ tagging t (d + 1)) (hh : Hashes o a)
    (hr : Hears o i t rid A mac mark κ a) {s} (hs : Sits t rid P (v i) κ d th i s) {r τ list own th'} (fit : Carries t d (b d) r)
    (tags : ∀ j ∈ (echoAt t d).erase i, τ j = mac j i th ((gear K G).said (plainFace t d) j ((b d j).entry i)))
    (c₄ : list i = lead o 64 (xofIn "private" [own])) (c₅ : own.length < 2 ^ 64) (c₇ : list.common.length < 2 ^ 64) (c₈ : list.row.length ≤ 256)
    (e' : th' = lead o 64 (hashIn "view" [List.ofFn th, list.common, list.row.flatMap List.ofFn])) :
    let z := eval a (s.take (gear K G) i [] (.layer (.reply r (handOf t (fieldsAt t d) (b d) i) τ (if d = 1 then none else some (total ((others (tagging t d) i).map (mark · i th)))) list own)))
    (d = lastOf t → z = some (.octets [1], { s with proc.live := false }, none)) ∧ (d < lastOf t → let l := others (tagging t (d + 1)) i
      ∃ s' τ' hs, z = some (.sealed (l.map (mark i · th'), hs, under (o (.inr (.inl (xofIn "view stream" [List.ofFn (total (l.map (mark · i th'))), List.ofFn th', le 2 (number t.receivers i)]))))
          (List.replicate 48 0 ++ body (linkAt t (d + 1) i) (b (d + 1) i) [] τ')), s', if d + 1 = lastOf t then some (key, u i, ringKept key.committee κ) else none) ∧
        hs.length = (if decide (i ∉ tagging t (d + 2)) then #((tagging t (d + 1)).erase i) else 0) ∧ Tags K t b mac (d + 1) th' i τ' ∧
        Sits t rid P (v i) κ (d + 1) th' i { s' with proc.age := d + 1 }) := by
  have dp := hs.depth co
  obtain ⟨⟨t, src, nn, ps, rid, fst, th, past, age, live, mem, ph⟩, ring, share, snt⟩ := s
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := hs
  replace h₉ := h₉ mi
  dsimp only at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  subst h₁ h₂ h₃ h₄ h₇ h₈ h₉
  let s : Seat G := ⟨⟨t, src, nn, ps, rid, fst, th, past, age, true, mem, ph⟩, ring, v i, snt⟩
  have all {d} : tagging t d ⊆ everyone t := (tagging_sub k).2.1
  have pass : Passes (fun z => eval a (s.needs (gear K G) i th z)) t age (b age) i τ := fun j m late past => by
    have mj : j ∈ (everyone t).erase i := mem_erase.2 ⟨ne_of_mem_erase m, all ((echo_sub hG k).1 (mem_of_mem_erase m))⟩
    show a (.old ring (.check j th ((gear K G).said (faceOf mem 0) j _) _)) = true
    rw [hr.check j mj, said_plain co h₆, co.tagged age pos le' j (mem_of_mem_erase m) i mi (ne_of_mem_erase m).symm, tags j m]; exact decide_eq_true rfl
  have wd (c : Prop) [Decidable c] {th'} : eval a (if c then wish (.wide src th') else pure 0 : Acts G Vals) = 0 := by split_ifs; exacts [hr.wide .., rfl]
  have sm : eval a (if s.proc.depth = 1 then pure (if age = 1 then none else some (total ((others (tagging t age) i).map (mark · i th)))).isNone else
      (if age = 1 then none else some (total ((others (tagging t age) i).map (mark · i th)))).elim (pure false) fun y => old ring (want (.due th (tagging t s.proc.depth) y)) : Acts G Bool) = true := by
    rw [dp]
    by_cases c : age = 1
    · rw [if_pos c, if_pos c]; rfl
    · rw [if_neg c, if_neg c]; exact (hr.due _ _ _ all).trans (decide_eq_true rfl)
  have head {z} (e : eval (fun z => eval a (s.needs (gear K G) i th z)) (replied i t mem (v i) rid 0 r (handOf t (fieldsAt t age) (b age) i) τ) = z) :
      eval a (s.take (gear K G) i [] (.layer (.reply r (handOf t (fieldsAt t age) (b age) i) τ (if age = 1 then none else some (total ((others (tagging t age) i).map (mark · i th)))) list own))) =
      eval a (let p := { s.proc with th := th', past := r :: past, memory := z.2.1 }
        match z.1.1 with
        | .sent c => do
          let last := p.t matches .reshare .. ∧ i ∉ p.t.receivers ∧ p.depth = 5
          let w ← old ring (want (.close .view th' (tagging p.t p.depth) last (p.bytes i (formOf (gear K G)) c 0 (← s.tags (gear K G) i (faceOf p.memory 0) th' c))))
          pure (some (.sealed w, { s with proc := { p with live := ¬ last } }, z.2.2.map fun x => (x.1, x.2, ⟨fun j => if j ∈ G.members x.1.committee then ring j else none, ∅⟩)))
        | _ => s.ends z.2.1) := by
    unfold Seat.take; dsimp only
    rw [if_neg (by obtain rfl | ⟨_, -, rfl⟩ := k <;> exact Bool.false_ne_true), if_pos ⟨rfl, (co.shows _ _ _ h₆).2.1 _ rfl⟩, Seat.reply, eval_bind, eval_old, hh.part _ _ _ _ c₅, if_neg (not_not.2 c₄)]
    dsimp only
    erw [ev_ite sm]
    rw [if_neg (by simp), eval_bind, eval_old, hh.view' c₇ c₈, ← e']
    erw [ev_ite (wd _)]
    rw [eval_bind, eval_via]
    erw [e]
    obtain ⟨⟨_ | _ | _ | _, _⟩, _⟩ := z <;> rfl
  refine ⟨fun c => ?_, fun c => ?_⟩
  · subst c
    obtain ⟨w, m, z, e, cf⟩ := co.ends i mi mem h₆ _ (fun z => (hh.ora _ z).trans (ora z)) r τ fit pass
    refine (head e).trans ?_
    simp only [Seat.ends, cf, eval_pure]; rfl
  · obtain ⟨w, m, e, pm⟩ := co.step age pos c i mi mem h₆ _ (fun z => (hh.ora _ z).trans (ora z)) r τ fit pass
    let q : Proc G := { s.proc with th := th', past := r :: past, memory := m }
    have dq : q.depth = age + 1 := by rw [Proc.depth, if_pos (co.shows _ _ _ pm).1]; exact congrArg (· + 1) h₅
    let τ' := eval a (s.tags (gear K G) i (faceOf m 0) th' (b (age + 1) i))
    have ls : (q.t matches .reshare .. ∧ i ∉ q.t.receivers ∧ q.depth = 5) ↔ i ∉ tagging t (age + 2) := by rw [dq]; exact last_iff k mi
    obtain ⟨hs, len, cl⟩ := hr.close th' (tagging t (age + 1)) (decide (i ∉ tagging t (age + 2))) (body (linkAt t (age + 1) i) (b (age + 1) i) [] τ') all
    refine ⟨{ s with proc := { q with live := ¬ (q.t matches .reshare .. ∧ i ∉ q.t.receivers ∧ q.depth = 5) } }, τ', hs, (head e).trans ?_, len, fun m' j mj => ?_,
      rfl, rfl, rfl, rfl, congrArg (· + 1) h₅, pm, rfl, rfl, fun m' => decide_eq_true fun w => ls.1 w m'⟩
    · dsimp only
      rw [eval_bind, eval_bind, eval_old, eval_pure]
      erw [bytes_body hG k (d := age + 1) (by omega) (a := q) rfl (congrArg (· + 1) h₅), decide_eq_decide.2 ls, dq, cl]
      split_ifs <;> rfl
    · simp only [τ', Seat.tags, (co.shows _ _ _ pm).2.2.2.2.2.2, if_pos m', eval_each]
      exact (hr.tag j mj _ _).trans (congrArg _ (said_plain co pm ..))
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
