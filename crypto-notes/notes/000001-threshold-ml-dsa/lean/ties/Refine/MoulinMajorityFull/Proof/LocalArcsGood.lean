import Refine.MoulinMajorityFull.Proof.DealBase
import Refine.MoulinMajorityFull.Proof.DealMath
import Refine.MoulinMajorityFull.Proof.LinkUnspent
import Refine.MoulinMajorityFull.Proof.LocalFlowNs
import Refine.MoulinMajorityFull.Proof.LocalRulesMeets
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β : Type}

def Learns (X : Tables) (P : α → Prop) (p : Prg α) (l : Line) : Prop :=
  (∀ z ∈ pointsAsked X p.run l, Risky z → ¬ Bad X z) → ∀ v l', exec X p.run l = (.ok (.ok v), l') → P v
section
variable {X : Tables} {P : β → Prop} {Q : α → Prop} {l : Line}
theorem meets_learns {T L : Type} {line : L → Line} {kind : T → Halt → Prop} {c} {p : Prg β} {R : T → L → β → Prop}
    (m : Meets X line kind c p l R) (h : Learns X P p l) : Meets X line kind c p l fun t L v => R t L v ∧ P v := fun hg => by
  have m := m hg
  rcases he : exec X p.run l with ⟨(e | v) | _ | _, l'⟩ <;> rw [he] at m
  · exact m
  · obtain ⟨t, L', h1, h2, h3⟩ := m; exact ⟨t, L', h1, h2, h3, h hg v l' he⟩
  · exact m
  · trivial
theorem Learns.bind {x : Prg α} {f : α → Prg β} (hx : Learns X Q x l) (hf : ∀ a l', Q a → Learns X P (f a) l') :
    Learns X P (x >>= f) l := fun hg v l' he => by
  rw [pointsAsked_prg_bind] at hg
  rw [exec_prg_bind] at he
  rcases e : exec X x.run l with ⟨(h | a) | _ | _, l₁⟩ <;> rw [e] at he hg <;> try cases he
  exact hf a l₁ (hx (fun z hz => hg z (List.mem_append_left _ hz)) a l₁ e) (fun z hz => hg z (List.mem_append_right _ hz)) v l' he
theorem learns_of {p : Prg β} (h : ∀ v, P v) : Learns X P p l := fun _ v _ _ => h v
theorem learns_pure {a : β} (h : P a) : Learns X P (pure a) l := fun _ v _ he => by cases he; exact h
theorem Learns.mono {p : Prg β} {P' : β → Prop} (h : Learns X P p l) (e : ∀ v, P v → P' v) : Learns X P' p l :=
  fun hg v l' he => e v (h hg v l' he)
def Knows (X : Tables) (c : Prop) (p : Prg α) : Prop := ∀ l, Learns X (fun _ => c) p l
variable {c d : Prop}
theorem Knows.map {p : Prg α} (h : Knows X c p) (f : α → β) : Knows X c (f <$> p) := fun l => by
  rw [map_eq_pure_bind]; exact (h l).bind fun _ _ a => learns_of fun _ => a
theorem Knows.seq {p : Prg (α → β)} {q : Prg α} (hp : Knows X c p) (hq : Knows X d q) : Knows X (c ∧ d) (p <*> q) := fun l => by
  rw [seq_eq_bind_map]; exact (hp l).bind fun g l' a => (hq.map g l').mono fun _ b => ⟨a, b⟩
theorem knows_mapM {c : α → Prop} {f : α → Prg β} (h : ∀ x, Knows X (c x) (f x)) :
    ∀ xs : List α, Knows X (∀ x ∈ xs, c x) (xs.mapM f)
  | [], _ => learns_of fun _ => nofun
  | x :: xs, l => by
    rw [List.mapM_cons]
    exact (h x l).bind fun _ l' a => (knows_mapM h xs l').bind fun _ _ b => learns_of fun _ => List.forall_mem_cons.2 ⟨a, b⟩
theorem knows_fn (f : Fun) (r : Risky (.inr f)) : Knows X (¬ Bad X (.inr f)) (query (.fn f)) :=
  fun _ hg _ _ _ => hg _ List.mem_cons_self r
end

variable [X : MoulinMajority.Rust.Ext]
def ArcsGood (H : Here G) : Prop := ∀ o ∈ (H.l.task.partyList ++ H.l.task.receiverList).erase H.l.party, ∀ u h z,
  arcPoint H o H.l.party o u h = some z ∨ arcPoint H o o H.l.party u h = some z → ¬ Bad X.toTables z
theorem ArcsGood.keep {H H' : Here G} (h : ArcsGood H) (hk : H'.keys = H.keys) (hr : H'.runs = H.runs) (hrid : H'.l.sid = H.l.sid)
    (ht : H'.l.task = H.l.task) (hs : H'.l.party = H.l.party) : ArcsGood H' := by
  unfold ArcsGood arcPoint Link.streamId at *; rw [hk, hr, hrid, ht, hs]; exact h
omit X in
theorem spot_risky {x : StreamId} {y : String × List Bytes} (h : x.input = some y) (w : Bytes) : Risky (.inr (.g (label y.1) w)) := by
  obtain ⟨u, b, i, j⟩ := x
  unfold StreamId.input at h
  rcases u with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> cases b <;> simp at h <;> (try subst h) <;> dsimp only [Risky] <;> decide
theorem knows_arc (H : Here G) (o i j : Party G) :
    Knows X.toTables (∀ u h z, arcPoint H o i j u h = some z → ¬ Bad X.toTables z) (H.arc o i j) := fun l => by
  have one (u : Use) (h : Bool) : Knows X.toTables (∀ z, arcPoint H o i j u h = some z → ¬ Bad X.toTables z)
      (if u = .online then drawnOf h <$> prfAt (H.keys o) "pad" ([H.l.sid, H.l.task.part i, H.l.task.part j] ++ [le 8 (modulus h)])
      else if o ∈ H.l.task.partners H.l.party then match (H.l.streamId i j u h).input with
        | some y => drawnOf h <$> gAt y.1 (H.runs o :: y.2)
        | none => pure 0
      else pure 0) := fun l => by
    unfold arcPoint
    split_ifs
    · exact ((knows_fn _ (by dsimp only [Risky]; decide)).map _ l).mono fun _ a z e => Option.some.inj e ▸ a
    · rcases hy : (H.l.streamId i j u h).input with _ | y
      · exact learns_of fun _ => nofun
      · exact ((knows_fn _ (spot_risky hy _)).map _ l).mono fun _ a z e => Option.some.inj e ▸ a
    · exact learns_of fun _ => nofun
  unfold Here.arc
  exact (knows_mapM (fun u => ((one u false).map _).seq (one u true)) uses l).bind fun _ _ a => learns_of fun _ u h =>
    have := a u (by simp [uses]); by cases h; exacts [this.1, this.2]
theorem learns_tail (K : Kem) {y : Landing G} (h0 : y.n = 0) (H : Here G) (l : Line) :
    Learns X.toTables (ArcsGood ·.2) ((Here.takeTail K y).run H) l := by
  rw [takeTail_rest]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, lift, StateT.run_lift]
  refine (learns_of (P := fun _ => True) fun _ => trivial).bind fun ⟨H', S⟩ l' _ hg v l₁ he => ?_
  have e := ((tailRest_first y H' S h0 l').1.symm.trans he)
  obtain rfl : (_, firstState y H') = v := Except.ok.inj (Exit.ok.inj (Prod.mk.inj e).1)
  refine ArcsGood.keep (H := H') ?_ rfl rfl rfl rfl rfl
  revert hg he
  unfold tailRest
  simp only [StateT.run_bind, lift, StateT.run_lift, if_pos h0]
  exact fun hg he => Learns.bind (P := fun _ => ArcsGood H')
    ((knows_mapM (fun j => ((knows_arc H' j H'.l.party j).map _).seq (knows_arc H' j j H'.l.party)) _ l').bind
      fun _ _ a => learns_of fun _ => a)
    (fun _ _ a => learns_of fun _ o ho u h z e => e.elim ((a o ho).1 u h z) ((a o ho).2 u h z)) hg _ _ he
theorem learns_send (K : Kem) {H : Here G} (h0 : H.l.n = 0) (b : Message G) (echo lists spread step) (l : Line) :
    Learns X.toTables (fun v => ∀ r, v.1 = .done r → ArcsGood v.2) ((Here.send K b echo lists spread step).run H) l := by
  simp only [Here.send, Role.oneRound, partyRole, StateT.run_bind]
  refine Learns.bind (Q := fun v => ∀ y, v.1 = .done y → y.n = 0)
    (fun _ ⟨_, H'⟩ l' he y e => by cases e; exact (sendHead_n _ b echo lists spread step H H' y l l' he).1.trans h0) ?_
  rintro ⟨y | m, H'⟩ l' a
  · simp only [map_eq_pure_bind]
    exact (learns_tail K (a y rfl) H' l').bind fun _ _ g => learns_pure fun _ _ => g
  · exact learns_pure nofun
omit X in
theorem learns_setup {X : Tables} (K : Kem) (d : Duty G) (H : Here G) (l : Line) :
    Learns X (·.2.l.n = H.l.n) ((setup K d).run H) l := by
  unfold setup
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  repeat' first
    | exact learns_pure rfl
    | (intro _ _ _ he; cases he; done)
    | refine (learns_of (P := fun _ => True) fun _ => trivial).bind fun _ _ _ => ?_
    | split
    | simp only [StateT.run_bind]
theorem learns_first (K : Kem) (d : Duty G) {H : Here G} (h0 : H.l.n = 0) (b : Message G) (echo lists spread step) (l : Line) :
    Learns X.toTables (fun v => ∀ r, v.1 = .done r → ArcsGood v.2) ((setup K d *> Here.send K b echo lists spread step).run H) l := by
  rw [seqRight_eq_bind, StateT.run_bind]
  exact (learns_setup K d H l).bind fun _ l' a => learns_send K (a.trans h0) b echo lists spread step l'

variable {H : Here G} (h : ArcsGood H) {o i j : Party G} {c : ℕ}
omit X in
theorem other_of_partner (ho : o ∈ H.l.task.partners H.l.party) : o ∈ (H.l.task.partyList ++ H.l.task.receiverList).erase H.l.party := by
  unfold Task.partners at ho
  split at ho
  · exact ho
  · have := (dealers_nodup H.l.task).mem_erase_iff.1 ho
    exact (List.mem_erase_of_ne this.1).2 (List.mem_append_left _ ((mem_sort _).2 (dealers_subset _ (List.mem_toFinset.2 this.2))))
omit X in
theorem ne_of_partner (ht : H.l.task.Ok) (ho : o ∈ H.l.task.partners H.l.party) : o ≠ H.l.party :=
  ((allParties_nodup ht).mem_erase_iff.1 (other_of_partner ho)).1
include h
theorem ArcsGood.run (ho : o ∈ H.l.task.partners H.l.party) (e : i = H.l.party ∧ j = o ∨ i = o ∧ j = H.l.party) {u : Use} {b : Bool}
    {w : String} {more : List Bytes} (hu : ∀ x y, StreamId.input (u, b, x, y) = some (w, le 2 x :: le 2 y :: more)) (hc : c < 2 ^ 21) :
    (X.gOf w (H.runs o :: le 2 (H.l.task.number i) :: le 2 (H.l.task.number j) :: more)).Unspent' (modulus b) 0 c := by
  have late : u ≠ .online := by rintro rfl; cases b <;> cases hu 0 0
  have hs : (H.l.streamId i j u b).input = some (w, le 2 (H.l.task.number i) :: le 2 (H.l.task.number j) :: more) := by
    rw [Link.streamId, hu, Fin.val_ofNat, Fin.val_ofNat, le_two_mod, le_two_mod]
  have hz : arcPoint H o i j u b = some (.inr (.g (label w)
      (encode (H.runs o :: le 2 (H.l.task.number i) :: le 2 (H.l.task.number j) :: more)))) := by rw [arcPoint, if_neg late, if_pos ho, hs]; rfl
  refine arcStream_unspent H o i j u b _ _ (by rw [arcStream, if_neg late, if_pos ho, hs]; rfl) hz ?_ c hc
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h _ (other_of_partner ho) u b _ (.inl hz), h _ (other_of_partner ho) u b _ (.inr hz)]
theorem ArcsGood.runStream (ho : o ∈ H.l.task.partners H.l.party) (ne : o ≠ H.l.party) (e : i = H.l.party ∧ j = o ∨ i = o ∧ j = H.l.party)
    {u : Use} {b : Bool} {w : String} {more : List Bytes} (hu : ∀ x y, StreamId.input (u, b, x, y) = some (w, le 2 x :: le 2 y :: more))
    (hc : c < 2 ^ 21) : (MoulinMajorityFull.runStream H.l.task H.runs H.l.party w i j more).Unspent' (modulus b) 0 c := by
  have := h.run ho e hu hc
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rwa [MoulinMajorityFull.runStream, if_pos rfl]
  · rwa [MoulinMajorityFull.runStream, if_neg ne]
theorem ArcsGood.show (ho : o ∈ H.l.task.partners H.l.party) (ne : o ≠ H.l.party) (e : i = H.l.party ∧ j = o ∨ i = o ∧ j = H.l.party)
    {f : ℕ} (hf : f < 32) (hc : c < 2 ^ 21) : (MoulinMajorityFull.runStream H.l.task H.runs H.l.party "show pad" i j [le 2 f]).Unspent' Moulin.P 0 c :=
  h.runStream ho ne e (u := .opening ⟨f, hf⟩) (b := false) (fun _ _ => rfl) hc
theorem ArcsGood.late (ho : o ∈ (H.l.task.partyList ++ H.l.task.receiverList).erase H.l.party) (e : i = H.l.party ∧ j = o ∨ i = o ∧ j = H.l.party)
    (b : Bool) (hc : c < 2 ^ 21) :
    (X.prfOf (H.keys o) "pad" [H.l.sid, H.l.task.part i, H.l.task.part j, le 8 (modulus b)]).Unspent' (modulus b) 0 c := by
  refine arcStream_unspent H o i j .online b _ _ (if_pos rfl) (if_pos rfl) ?_ c hc
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h _ ho .online b _ (.inl (if_pos rfl)), h _ ho .online b _ (.inr (if_pos rfl))]
theorem ArcsGood.deal (ht : H.l.task.Ok) (b : Bool)
    (hc : ∀ f : Bool, Check.ceilDiv (if f then (H.l.task.plan.count H.l.task b).2 else (H.l.task.plan.count H.l.task b).1) H.l.task.width < 2 ^ 21) :
    DealUnspent H b := fun j hj w hw f => by
  have ne := ne_of_partner ht hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨h.runStream hj ne (.inl ⟨rfl, rfl⟩) (u := .point b) (fun _ _ => rfl) (hc f),
      h.runStream hj ne (.inr ⟨rfl, rfl⟩) (u := .point b) (fun _ _ => rfl) (hc f)⟩
  · exact ⟨h.runStream hj ne (.inl ⟨rfl, rfl⟩) (u := .deal b) (fun _ _ => rfl) (hc f),
      h.runStream hj ne (.inr ⟨rfl, rfl⟩) (u := .deal b) (fun _ _ => rfl) (hc f)⟩
end Refine.MoulinMajorityFull
