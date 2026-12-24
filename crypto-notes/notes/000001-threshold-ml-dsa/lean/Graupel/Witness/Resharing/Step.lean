import Graupel.Statement.Resharing.Game
import Graupel.Witness.RunBase
/-! # Graupel across resharing: the seven rounds of one party, for fixed answers of the oracles -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {g : (z : Oracles) → z.Ans} {ek : Seat L → kem.EK}
  {i : Party} {ρ : Ring kem} {β γ : Type} {n : ℕ}

/-! ## Code on a key store -/
variable (F g ek i) in
abbrev Acts (p : Steps E L kem.CT β) (ρ : Ring kem) (P : β × Ring kem → Prop) : Prop := Sure g (p.serve (answer F ek i) ρ) P
variable (F g ek i) in
/-- The code gives v and leaves the store as it is. -/
abbrev Gets (p : Steps E L kem.CT β) (ρ : Ring kem) (v : β) : Prop := Acts F g ek i p ρ (· = (v, ρ))
theorem Acts.next {p : Steps E L kem.CT β} {f : β → Steps E L kem.CT γ} {P P'} (h : Acts F g ek i p ρ P)
    (h' : ∀ y, P y → Acts F g ek i (f y.1) y.2 P') : Acts F g ek i (p >>= f) ρ P' := sure_serve_bind.2 (Sure.mono h h')
theorem Gets.next {p : Steps E L kem.CT β} {f : β → Steps E L kem.CT γ} {v P} (h : Gets F g ek i p ρ v)
    (h' : Acts F g ek i (f v) ρ P) : Acts F g ek i (p >>= f) ρ P := Acts.next h fun _ e => e ▸ h'
theorem Gets.last {p : Steps E L kem.CT β} {f : β → γ} {v} {P : γ × Ring kem → Prop} (h : Gets F g ek i p ρ v) (h' : P (f v, ρ)) :
    Acts F g ek i (f <$> p) ρ P := h.next h'
theorem gets_hash (x) : Gets F g ek i (digestOf x) ρ (F.hash (.inr x)) := rfl
theorem gets_each {f : Fin n → Steps E L kem.CT β} {v : Fin n → β} (h : ∀ k, Gets F g ek i (f k) ρ (v k)) :
    Gets F g ek i (each n f) ρ v := by
  induction n with
  | zero => exact Prod.ext (Subsingleton.elim ..) rfl
  | succ n ih => exact (h 0).next ((ih fun k => h k.succ).next (Prod.ext (Fin.cons_self_tail v) rfl))
/-- The list with the entries v at the places that p marks. -/
def marked (p : Fin n → Prop) (v : Fin n → β) (k : Fin n) : Option β := if p k then some (v k) else none
theorem marked_pos {p : Fin n → Prop} {v : Fin n → β} {k} (h : p k) : marked p v k = some (v k) := if_pos h
theorem marked_neg {p : Fin n → Prop} {v : Fin n → β} {k} (h : ¬ p k) : marked p v k = none := if_neg h
theorem on_marked {p : Fin n → Prop} {v : Fin n → β} : On p (marked p v) := fun k => by
  by_cases m : p k <;> simp [marked, m]
theorem gets_whenever {p : Fin n → Prop} {f : Fin n → Steps E L kem.CT β} {v : Fin n → β} (h : ∀ k, Gets F g ek i (f k) ρ (v k)) :
    Gets F g ek i (whenever p f) ρ (marked p v) := gets_each fun k => by
  unfold marked
  split_ifs
  exacts [(h k).last rfl, rfl]
/-- A loop whose step at k needs A k, gives B k, and keeps both at the other places. -/
theorem acts_slots {f : Number → Steps E L kem.CT β} {v : Number → β} {I : Ring kem → Prop} {A B : Number → Ring kem → Prop}
    (h : ∀ k ρ, I ρ → A k ρ → Acts F g ek i (f k) ρ fun y => y.1 = v k ∧ I y.2 ∧ B k y.2 ∧
      ∀ j, j ≠ k → (A j ρ → A j y.2) ∧ (B j ρ → B j y.2)) (e : Fin n → Number) (inj : Injective e) (h₀ : I ρ) (a : ∀ k, A (e k) ρ) :
    Acts F g ek i (each n fun k => f (e k)) ρ fun y => y.1 = (fun k => v (e k)) ∧ I y.2 ∧ (∀ k, B (e k) y.2) ∧
      ∀ j, (∀ k, j ≠ e k) → B j ρ → B j y.2 := by
  induction n generalizing ρ with
  | zero => exact ⟨Subsingleton.elim .., h₀, fun k => k.elim0, fun _ _ => id⟩
  | succ n ih =>
    have ne (k : Fin n) : e k.succ ≠ e 0 := fun c => Fin.succ_ne_zero k (inj c)
    refine (h _ ρ h₀ (a 0)).next fun y ⟨u, i', b, o⟩ => (ih (fun k => e k.succ) (inj.comp (Fin.succ_injective n)) i'
      fun k => (o _ (ne k)).1 (a _)).next fun z ⟨u', i'', b', o'⟩ => ⟨?_, i'', fun k => ?_, fun j m s => ?_⟩
    · rw [u, u']; exact Fin.cons_self_tail fun k => v (e k)
    · exact Fin.cases (o' _ (fun k => (ne k).symm) b) b' k
    · exact o' _ (fun k => m _) ((o _ (m 0)).2 s)
theorem acts_loop {f : Number → Steps E L kem.CT β} {v : Number → β} {I : Ring kem → Prop} {A B : Number → Ring kem → Prop}
    (h : ∀ k ρ, I ρ → A k ρ → Acts F g ek i (f k) ρ fun y => y.1 = v k ∧ I y.2 ∧ B k y.2 ∧
      ∀ j, j ≠ k → (A j ρ → A j y.2) ∧ (B j ρ → B j y.2)) (h₀ : I ρ) (a : ∀ k, A k ρ) :
    Acts F g ek i (each 256 f) ρ fun y => y.1 = v ∧ I y.2 ∧ ∀ k, B k y.2 :=
  Sure.mono (acts_slots h id injective_id h₀ a) fun _ u => ⟨u.1, u.2.1, u.2.2.1⟩
def keyAt (ρ : Ring kem) : Ref → Key | .held j => ρ.held j | .made r k => ρ.made r k
def coinAt (ρ : Ring kem) (i : Party) (me : Number) : Key := if me.val < 128 then ρ.held i else ρ.hk
/-- The lasting keys of two stores are equal. -/
def Lasts (ρ ρ' : Ring kem) : Prop := ρ'.dk = ρ.dk ∧ ρ'.hk = ρ.hk ∧ ρ'.held = ρ.held
theorem Lasts.coin {ρ'} (h : Lasts ρ ρ') (me) : coinAt ρ' i me = coinAt ρ i me := by rw [coinAt, h.2.1, h.2.2, coinAt]
theorem put_same (f : ℕ → Number → β) (r k v) : put f r k v r k = v := by simp [put]
theorem put_ne (f : ℕ → Number → β) (r) {j k} (h : j ≠ k) (v) : put f r k v r j = f r j := by simp [put, h]
variable {r : ℕ} {o : Role L} {c : Core E L} {P : Number → Prop} {rid view tid : Digest} {name : TagName}
variable (F) in
/-- The tags for the pairs with the participants that P marks, under the names that sender gives. -/
def tagsAt (ρ : Ring kem) (r : ℕ) (o : Role L) (P : Number → Prop) (rid : Digest) (name : TagName) (view : Digest)
    (sender : Number → Number) : Number → Option Key :=
  marked (fun k => P k ∧ k ≠ o.me) fun k => F.prf (keyAt ρ (o.ref r k)) (.tag (o.tagIn rid name view k (sender k)))
theorem gets_tag (ref x) : Gets F g ek i (keys (.tag ref x)) ρ (F.prf (keyAt ρ ref) (.tag x)) := by cases ref <;> exact rfl
theorem gets_test (ref x t) : Gets F g ek i (keys (.test ref x t)) ρ (decide (F.prf (keyAt ρ ref) (.tag x) = t)) := by
  cases ref <;> exact rfl
theorem gets_tags : Gets F g ek i (o.tags r P rid name view) ρ (tagsAt F ρ r o P rid name view fun _ => o.me) :=
  gets_whenever fun _ => gets_tag ..
theorem gets_heard : Gets F g ek i (o.heard r P rid name view (tagsAt F ρ r o P rid name view id)) ρ True := by
  unfold Role.heard
  refine Gets.last (gets_whenever fun k => gets_test _ _ _) (Prod.ext ?_ rfl)
  refine eq_true ⟨on_marked, fun k => ?_⟩
  by_cases m : P k ∧ k ≠ o.me
  · rw [marked_pos m, tagsAt, marked_pos m]; simp
  · rw [marked_neg m]; simp

/-! ## The rounds -/
variable (F ek) in
def capsule (ρ : Ring kem) (i : Party) (o : Role L) (tid : Digest) (k : Number) : kem.CT × Key :=
  kem.encaps (ek (o.q.seat k)) (F.prf (coinAt ρ i o.me) (.capsule o.me o.fresh k tid))
theorem acts_greet (q me) : Acts F g ek i (greet c r q me) ρ fun y => ∃ fresh, let o : Role L := ⟨q, me, fresh⟩
    let tid := F.hash (.inr (q.task c.names)); let u := F.prf (coinAt ρ i me) (.draw me fresh .nonce tid)
    y.1 = (.greeting u (marked (q.Keyed me) fun k => (capsule F ek ρ i o tid k).1), c.put r (.greeted o tid u)) ∧
      Lasts ρ y.2 ∧ ∀ k, q.Keyed me k → y.2.sent r k = some (capsule F ek ρ i o tid k) := fun fresh _ => by
  refine (gets_hash _).next (Gets.next (v := F.prf (coinAt ρ i me) (.draw me fresh .nonce _)) rfl ?_)
  refine Acts.next (acts_loop (I := Lasts ρ) (A := fun _ _ => True)
    (v := marked (q.Keyed me) fun k => (capsule F ek ρ i ⟨q, me, fresh⟩ (F.hash (.inr (q.task c.names))) k).1)
    (B := fun k ρ' => q.Keyed me k → ρ'.sent r k = some (capsule F ek ρ i ⟨q, me, fresh⟩ (F.hash (.inr (q.task c.names))) k))
    (fun k ρ' l _ => ?_) ⟨rfl, rfl, rfl⟩ fun _ => trivial) fun y u => by exact ⟨fresh, by rw [u.1], u.2⟩
  unfold marked
  split_ifs with m
  · have e : capsule F ek ρ' i ⟨q, me, fresh⟩ (F.hash (.inr (q.task c.names))) k =
        capsule F ek ρ i ⟨q, me, fresh⟩ (F.hash (.inr (q.task c.names))) k := by
      simp only [capsule, l.coin]
    exact ⟨congrArg (some ·.1) e, l, fun _ => (put_same ..).trans (congrArg some e),
      fun j ne => ⟨id, fun b m => (put_ne _ _ ne _).trans (b m)⟩⟩
  · exact ⟨rfl, l, fun u => (m u).elim, fun _ _ => ⟨id, id⟩⟩
variable (F) in
/-- The key that the party me forms with k, from its own capsule and the one that it got. -/
def pairKey (dk : kem.DK) (me k : Number) (tid : Digest) (own : kem.CT × Key) (got : kem.CT) : Key :=
  let half (s : Key) (a b : Number) := F.prf s (.pair a b tid (if me < k then own.1 else got) (if me < k then got else own.1))
  xor (half own.2 me k) (half (kem.decaps dk got) k me)
theorem acts_join {nonce u} {own : Number → kem.CT × Key} {got : Number → kem.CT} (h : c.runs r = .greeted o tid nonce)
    (full : On (fun k => o.q.Old k ∨ o.q.New k) u) (mine : u o.me = some nonce)
    (sent : ∀ k, o.q.Keyed o.me k → ρ.sent r k = some (own k)) :
    Acts F g ek i (advance c r (.greetings u (marked (o.q.Keyed o.me) got))) ρ fun y => let rid := F.hash (.inr (.run tid u))
      y.1 = (.tags (tagsAt F y.2 r o o.q.Old rid .joined rid fun _ => o.me), c.put r (.joined o rid)) ∧
      Lasts ρ y.2 ∧ ∀ k, o.q.Keyed o.me k → y.2.made r k = pairKey F ρ.dk o.me k tid (own k) (got k) := by
  simp only [advance, h]
  rw [if_pos ⟨full, mine, on_marked⟩]
  refine (gets_hash _).next (Acts.next (acts_loop (I := Lasts ρ) (v := fun _ => ()) (A := fun k ρ' => o.q.Keyed o.me k → ρ'.sent r k = some (own k))
    (B := fun k ρ' => o.q.Keyed o.me k → ρ'.made r k = pairKey F ρ.dk o.me k tid (own k) (got k))
    (fun k ρ' l a => ?_) ⟨rfl, rfl, rfl⟩ sent) fun y u => gets_tags.last ⟨rfl, u.2⟩)
  unfold marked
  split_ifs with m
  · have e : (Ring.answer F ek i (.link r o.me k tid (got k)) ρ').2 = { ρ' with
        sent := put ρ'.sent r k none, made := put ρ'.made r k (pairKey F ρ.dk o.me k tid (own k) (got k)) } := by
      simp only [Ring.answer, a m, Option.elim, pairKey, l.1]
    refine Sure.mono (P := (· = ((), (Ring.answer F ek i (.link r o.me k tid (got k)) ρ').2))) rfl ?_
    rintro _ rfl
    rw [e]
    exact ⟨rfl, l, fun _ => put_same .., fun j ne => ⟨fun b m => (put_ne _ _ ne _).trans (b m), fun b m => (put_ne _ _ ne _).trans (b m)⟩⟩
  · exact ⟨rfl, l, fun u => (m u).elim, fun _ _ => ⟨id, id⟩⟩
variable (F) in
def streamAt (ρ : Ring kem) (r : ℕ) (me k : Number) (rid : Digest) (pad : Bool) : Point :=
  F.prf (ρ.made r k) (.point rid (min me k) (max me k) pad)
theorem gets_point (me k pad) : Gets F g ek i (keys (.point r me k rid pad)) ρ (streamAt F ρ r me k rid pad) := rfl
theorem gets_draw (me s d) : Gets F g ek i (keys (.draw me s d view)) ρ (F.prf (coinAt ρ i me) (.draw me s d view)) := rfl
theorem acts_deal (h : c.runs r = .joined o rid) (old : o.me.val < 128) :
    let T := L.t o.q.new; let s (j : Party) := streamAt F ρ r o.me (newNo j) rid (j ∉ low T)
    let v : Point := (lagrange o.q.signers o.me.party • c.held.elim 0 (·.secrets.share),
      fun l => blind (F.prf (coinAt ρ i o.me) (.draw o.me o.fresh .blinds rid) l))
    let s' := marked (·.val < L.n o.q.new) s
    Gets F g ek i (advance c r (.tags (tagsAt F ρ r o (fun k => o.q.Old k ∨ o.q.New k) rid .joined rid id))) ρ
      (.points (fun j => if j ∈ low T then none else (s' j).map (through T v (fun k => (s' k).getD 0) j + ·))
        (tagsAt F ρ r o o.q.New rid .dealt rid fun _ => o.me), c.put r .idle) := by
  simp only [advance, h]
  rw [if_neg (by omega)]
  refine gets_heard.next ?_
  rw [if_pos trivial]
  refine (gets_draw ..).next (Gets.next (gets_whenever fun _ => gets_point _ _ _) ?_)
  exact gets_tags.last rfl
theorem acts_add {x} (h : c.runs r = .joined o rid) (new : 128 ≤ o.me.val)
    (full : On (fun j => j ∈ o.q.signers ∧ ¬ o.me.party ∈ low (L.t o.q.new)) x) :
    let near := o.me.party ∈ low (L.t o.q.new); let s (j : Party) := streamAt F ρ r o.me (oldNo j) rid (¬ near)
    let b := F.prf (coinAt ρ i o.me) (.draw o.me o.fresh .bytes rid)
    Gets F g ek i (advance c r (.points x (tagsAt F ρ r o o.q.Old rid .dealt rid id))) ρ (.bytes b,
      c.put r (.added o rid (∑ j ∈ o.q.signers, if near then s j else (x j).getD 0 - s j) b)) := by
  simp only [advance, h]
  rw [if_pos ⟨new, full⟩]
  refine gets_heard.next ?_
  rw [if_pos trivial]
  refine Gets.next (gets_whenever fun _ => gets_point _ _ _) ((gets_draw ..).next ?_)
  exact congrArg (fun p => ((Reply.bytes _, c.put r (.added o rid p _)), ρ)) (sum_congr rfl fun j m => by rw [marked_pos m]; rfl)
theorem acts_weigh {x p b} (h : c.runs r = .added o rid p b) (full : On (·.val < L.n o.q.new) x) (mine : x o.me.party = some b) :
    let view := F.hash (.inr (.view rid x))
    Gets F g ek i (advance c r (.bytes x)) ρ (.tags (tagsAt F ρ r o o.q.New rid .weights view fun _ => o.me),
      c.put r (.weighed o rid view p fun l k => (g (.inr (rid, x)) l k).val - 128)) := by
  simp only [advance, h]
  rw [if_pos ⟨full, mine⟩]
  exact (gets_hash _).next (Gets.next (v := g (.inr (rid, x))) rfl (gets_tags.last rfl))
theorem acts_list {p w} (h : c.runs r = .weighed o rid view p w) :
    Gets F g ek i (advance c r (.tags (tagsAt F ρ r o o.q.New rid .weights view id))) ρ
      (.list (listOf c.table w p), c.put r (.listed o rid view p.1 (listOf c.table w p))) := by
  simp only [advance, h]
  refine gets_heard.next ?_
  rw [if_pos trivial]
  rfl
theorem acts_store {l x v} (h : c.runs r = .listed o rid view x v) (ok : On (·.val < L.n o.q.new) l ∧ l o.me.party = some v ∧
      Passes (L.t o.q.new) (L.n o.q.new) (fun k => (l k).getD 0) ∧ c.held.isNone) :
    Acts F g ek i (advance c r (.lists l)) ρ fun y => (∃ t, y.1.1 = .stored t) ∧ y.1.2.held.map (·.secrets.share) = some x ∧
      y.1.2.held.map (·.secrets.handle) = some (F.hash (.inr (.group c.table.toPublished (L.t o.q.new) (L.n o.q.new)
        (F.hash (.inr (.handle view l)))))) := by
  simp only [advance, h]
  rw [if_pos ok]
  exact (gets_hash _).next (Acts.next (P := fun _ => True) (sure_all _ fun _ => trivial) fun _ _ =>
    (gets_hash _).next (gets_tags.last ⟨⟨_, rfl⟩, rfl, rfl⟩))
theorem acts_refuse {l x v} (h : c.runs r = .listed o rid view x v)
    (no : ¬ (l o.me.party = some v ∧ Passes (L.t o.q.new) (L.n o.q.new) fun k => (l k).getD 0)) :
    Gets F g ek i (advance c r (.lists l)) ρ (.dropped, c.put r .idle) := by
  simp only [advance, h]
  rw [if_neg fun u => no ⟨u.2.1, u.2.2.1⟩]
  rfl
end Graupel.Reshare.Control
