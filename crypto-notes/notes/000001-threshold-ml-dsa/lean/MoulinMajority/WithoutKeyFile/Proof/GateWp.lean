import MoulinMajority.WithoutKeyFile.Proof.GatePlan
open Common MoulinMajority.ByteBlame MoulinMajority.ByteBlame.Road MoulinMajority.Linking.Keep
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Gate
open Classical Finset Shared.Games Moulin.Proof Common
open Common.Hop (eval)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β ι : Type} {k : Kit G} {g : Fix'} {m m' : ByteBlame.CoordRuns G} {z z' z'' : Road.St G} {U U' : Finset (Party G)}

section
variable {p : Prog (Finding.Asked G) (Two ByteMove.Reply (Asks G)) α} {Q Q' : α → Road.St G → Finset (Party G) → Prop}
theorem Wq.both {I : Road.St G → Prop} (hI : Road.Steady k g I) (hz : I z) (h : Wq k g p z U Q) (hQ : ∀ a z' U', I z' → Q a z' U' → Q' a z' U') :
    Wq k g p z U Q' := by
  induction p generalizing z U with
  | ret a => exact hQ _ _ _ hz h
  | draw p f ih => exact fun b hb => ih b hz (h b hb)
  | ask x f ih =>
    rcases x with x | _ | x
    · exact ⟨fun y z' hr => ih _ (hI x z y z' hz hr) (h.1 y z' hr), fun y e => ih _ hz (h.2 y e)⟩
    · exact ih _ hz h
    · exact fun a z' e hf => ih _ (hI.free hf hz) (h a z' e hf)
theorem Wq.mono (h : Wq k g p z U Q) (hQ : ∀ a z' U', Q a z' U' → Q' a z' U') : Wq k g p z U Q' :=
  h.both (I := fun _ => True) (fun _ _ _ _ _ _ => _root_.trivial) _root_.trivial fun _ _ _ _ => hQ _ _ _
theorem Wq.trivial : Wq k g p z U fun _ _ _ => True := by
  induction p generalizing z U with
  | ret a => exact True.intro
  | draw p f ih => exact fun b _ => ih b
  | ask x f ih =>
    rcases x with x | _ | x
    exacts [⟨fun _ _ _ => ih _, fun _ _ => ih _⟩, ih _, fun _ _ _ _ => ih _]
theorem Wq.bind {f : α → Prog _ _ β} {Q : β → Road.St G → Finset (Party G) → Prop} (h : Wq k g p z U fun a z' U' => Wq k g (f a) z' U' Q) :
    Wq k g (p.bind f) z U Q := by
  induction p generalizing z U with
  | ret a => exact h
  | draw p f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    rcases x with x | _ | x
    exacts [⟨fun y z' hr => ih _ (h.1 y z' hr), fun y e => ih _ (h.2 y e)⟩, ih _ h, fun a z' e hf => ih _ (h a z' e hf)]
theorem Wq.and (h : Wq k g p z U Q) (h' : Wq k g p z U Q') : Wq k g p z U fun a z' U' => Q a z' U' ∧ Q' a z' U' := by
  induction p generalizing z U with
  | ret a => exact ⟨h, h'⟩
  | draw p f ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x f ih =>
    rcases x with x | _ | x
    exacts [⟨fun y z' u => ih _ (h.1 y z' u) (h'.1 y z' u), fun y u => ih _ (h.2 y u) (h'.2 y u)⟩, ih _ h h',
      fun a z' e u => ih _ (h a z' e u) (h' a z' e u)]
theorem Wq.more {Q : α → Road.St G → Prop} (h : Wq k g p z U fun a z' _ => Q a z') (e : U ⊆ U') : Wq k g p z U' fun a z' _ => Q a z' := by
  induction p generalizing z U U' with
  | ret a => exact h
  | draw p f ih => exact fun b hb => ih b (h b hb) e
  | ask x f ih =>
    rcases x with x | _ | x
    exacts [⟨fun y z' hr => ih _ (h.1 y z' hr) e, fun y u => ih _ (h.2 y u) (union_subset_union_left e)⟩, ih _ h e,
      fun a z' u hf => h a z' (e.trans u) hf]
end
section
variable {p : Prog (Finding.Asked G) (Two ByteMove.Reply (Asks G)) α} {Q Q' : α → Road.St G → Prop}
theorem Wp.both {I : Road.St G → Prop} (hI : Road.Steady k g I) (hz : I z) (h : Wp k g p z Q) (hQ : ∀ a z', I z' → Q a z' → Q' a z') :
    Wp k g p z Q' := Wq.both hI hz h fun _ _ _ => hQ _ _
theorem Wp.trivial : Wp k g p z fun _ _ => True := Wq.trivial
theorem Wp.bind {f : α → Prog _ _ β} {Q : β → Road.St G → Prop} (h : Wp k g p z fun a z' => Wp k g (f a) z' Q) : Wp k g (p.bind f) z Q :=
  Wq.bind (Wq.mono h fun _ _ _ u => Wq.more u (empty_subset _))
theorem Wp.and (h : Wp k g p z Q) (h' : Wp k g p z Q') : Wp k g p z fun a z' => Q a z' ∧ Q' a z' := Wq.and h h'
end

variable {p : ByteBlame.Coordinator G α} {Q Q' : α → ByteBlame.CoordRuns G → Road.St G → Prop}
theorem Gives.both {I : Road.St G → Prop} (hI : Road.Steady k g I) (hz : I z) (h : Gives k g p m z Q)
    (hQ : ∀ a m' z', I z' → Q a m' z' → Q' a m' z') : Gives k g p m z Q' := Wp.both hI hz h fun _ _ => hQ _ _ _
theorem Gives.mono (h : Gives k g p m z Q) (hQ : ∀ a m' z', Q a m' z' → Q' a m' z') : Gives k g p m z Q' :=
  h.both (I := fun _ => True) (fun _ _ _ _ _ _ => trivial) trivial fun _ _ _ _ => hQ _ _ _
theorem Gives.steady {I : Road.St G → Prop} (hI : Road.Steady k g I) (hz : I z) (hQ : ∀ a m' z', I z' → Q a m' z') : Gives k g p m z Q :=
  Wp.both hI hz Wp.trivial fun _ _ h _ => hQ _ _ _ h
theorem Gives.pure {a : α} (h : Q a m z) : Gives k g (Pure.pure a) m z Q := h
theorem Gives.bind {f : α → ByteBlame.Coordinator G β} {Q : β → ByteBlame.CoordRuns G → Road.St G → Prop} (h : Gives k g p m z fun a m' z' => Gives k g (f a) m' z' Q) :
    Gives k g (p >>= f) m z Q := Wp.bind h
theorem Gives.map {f : α → β} {Q : β → ByteBlame.CoordRuns G → Road.St G → Prop} (h : Gives k g p m z fun a => Q (f a)) : Gives k g (f <$> p) m z Q :=
  Wp.bind h
theorem Gives.hear {v : ByteBlame.View G} {Q : ByteBlame.CorruptReply G → ByteBlame.CoordRuns G → Road.St G → Prop} (h : ∀ a z', Road.Free k g m.1 z z' → Q a m z') :
    Gives k g (ByteBlame.askCorrupt v) m z Q := fun a z' _ => h a z'
theorem Gives.drawn {n} {Q : Bytes → ByteBlame.CoordRuns G → Road.St G → Prop} (h : ∀ a : Bytes, a.length = n → Q a m z) : Gives k g (ByteBlame.drawn n) m z Q :=
  fun _ _ => h _ List.length_ofFn
theorem Gives.each {n : ℕ} {f : Fin n → ByteBlame.Coordinator G α} (I : ByteBlame.CoordRuns G → Road.St G → Prop) (Pre : Fin n → ByteBlame.CoordRuns G → Road.St G → Prop)
    (Post : Fin n → α → ByteBlame.CoordRuns G → Road.St G → Prop)
    (turn : ∀ j m z, I m z → Pre j m z → Gives k g (f j) m z fun y m' z' => I m' z' ∧ Post j y m' z' ∧
      ∀ j' ≠ j, (Pre j' m z → Pre j' m' z') ∧ ∀ y', Post j' y' m z → Post j' y' m' z')
    (hI : I m z) (hP : ∀ j, Pre j m z) :
    Gives k g (Common.each n f) m z fun y m' z' => I m' z' ∧ ∀ j, Post j (y j) m' z' := by
  induction n generalizing m z I with
  | zero => exact ⟨hI, fun j => j.elim0⟩
  | succ n ih =>
    refine Gives.bind ((turn 0 m z hI (hP 0)).mono fun y m₁ z₁ h₁ => Gives.bind ?_)
    refine (ih (fun m z => I m z ∧ Post 0 y m z) (fun j => Pre j.succ) (fun j => Post j.succ) (fun j m z hI hP => ?_)
      ⟨h₁.1, h₁.2.1⟩ fun j => (h₁.2.2 _ (Fin.succ_ne_zero j)).1 (hP _)).mono fun v m₂ z₂ h₂ => ⟨h₂.1.1, fun j => ?_⟩
    · exact (turn j.succ m z hI.1 hP).mono fun y' m' z' h => ⟨⟨h.1, (h.2.2 0 (Fin.succ_ne_zero j).symm).2 y hI.2⟩, h.2.1,
        fun j' e => h.2.2 j'.succ fun e' => e (Fin.succ_injective _ e')⟩
    · exact Fin.cases h₂.1.2 h₂.2 j

theorem Gives.and (h : Gives k g p m z Q) (h' : Gives k g p m z Q') :
    Gives k g p m z fun a m' z' => Q a m' z' ∧ Q' a m' z' := Wp.and h h'
theorem Gives.anyBind {f : α → ByteBlame.Coordinator G β} {Q} (h : ∀ a m z, Gives k g (f a) m z Q) : Gives k g (p >>= f) m z Q :=
  Gives.bind (Gives.steady (I := fun _ => True) (fun _ _ _ _ _ _ => trivial) trivial fun a m z _ => h a m z)
theorem Gives.ite {c : Prop} [Decidable c] {q : ByteBlame.Coordinator G α} (a : c → Gives k g p m z Q) (b : ¬ c → Gives k g q m z Q) :
    Gives k g (if c then p else q) m z Q := by split_ifs with e; exacts [a e, b e]
theorem ite_gives {c : Prop} [Decidable c] {q : ByteBlame.Coordinator G α} (a : c → Gives k g p m z Q) (b : ¬ c → Gives k g q m z Q) :
    Gives k g (if c then p else q) m z Q := .ite a b

variable (k g) in
def Yields (p : ByteBlame.Coordinator G α) (z : Road.St G) (a : α) : Prop := ∀ m Q, Q a m z → Gives k g p m z Q
theorem Yields.then {a : α} {f : α → ByteBlame.Coordinator G β} {Q : β → ByteBlame.CoordRuns G → Road.St G → Prop} (h : Yields k g p z a) (u : Gives k g (f a) m z Q) :
    Gives k g (p >>= f) m z Q := Gives.bind (h m _ u)
theorem yields_pure (a : α) : Yields k g (pure a) z a := fun _ _ h => h
theorem Yields.bind {a : α} {f : α → ByteBlame.Coordinator G β} {b} (h : Yields k g p z a) (u : Yields k g (f a) z b) : Yields k g (p >>= f) z b :=
  fun m Q q => h.then (u m Q q)
theorem Yields.map {a : α} (f : α → β) (h : Yields k g p z a) : Yields k g (f <$> p) z (f a) := fun m _ q => Gives.map (h m _ q)
theorem Yields.seq {f : ByteBlame.Coordinator G (α → β)} {φ a} (h : Yields k g f z φ) (u : Yields k g p z a) : Yields k g (f <*> p) z (φ a) :=
  h.bind (u.map φ)
theorem Yields.of_eq {a b : α} (h : Yields k g p z a) (e : a = b) : Yields k g p z b := e ▸ h
theorem yields_mapM {f : ι → ByteBlame.Coordinator G α} {v : ι → α} (l : List ι) (h : ∀ i, Yields k g (f i) z (v i)) : Yields k g (l.mapM f) z (l.map v) := by
  induction l with
  | nil => exact yields_pure _
  | cons i l ih => rw [List.mapM_cons]; exact (h i).bind (ih.bind (yields_pure _))
theorem yields_each {n : ℕ} {f : Fin n → ByteBlame.Coordinator G α} {v : Fin n → α} (h : ∀ i, Yields k g (f i) z (v i)) : Yields k g (each n f) z v :=
  fun m _ q => (Gives.each (fun m' z' => m' = m ∧ z' = z) (fun _ _ _ => True) (fun j y _ _ => y = v j)
    (fun j _ _ e _ => by obtain ⟨rfl, rfl⟩ := e; exact h j _ _ ⟨⟨rfl, rfl⟩, rfl, fun _ _ => ⟨id, fun _ => id⟩⟩) ⟨rfl, rfl⟩ fun _ => trivial).mono
    fun y _ _ e => by obtain ⟨⟨rfl, rfl⟩, e⟩ := e; rw [funext e]; exact q
theorem yields_anyM {f : ι → ByteBlame.Coordinator G Bool} {v : ι → Bool} (l : List ι) (h : ∀ i, Yields k g (f i) z (v i)) :
    Yields k g (l.anyM f) z (l.any v) := by
  induction l with
  | nil => exact yields_pure _
  | cons i l ih =>
    rw [List.anyM]; refine (h i).bind ?_
    rw [List.any_cons]; cases v i
    exacts [ih, yields_pure _]
theorem yields_filterM {f : ι → ByteBlame.Coordinator G Bool} {v : ι → Bool} (l : List ι) (h : ∀ i, Yields k g (f i) z (v i)) :
    Yields k g (l.filterM f) z (l.filter v) := by
  have aux (l acc : List ι) : Yields k g (List.filterAuxM f l acc) z ((l.filter v).reverse ++ acc) := by
    induction l generalizing acc with
    | nil => exact yields_pure _
    | cons i l ih =>
      rw [List.filterAuxM]; refine (h i).bind ((ih _).of_eq ?_)
      cases e : v i <;> simp [e]
  unfold List.filterM
  exact (aux l []).bind ((yields_pure _).of_eq (by simp))
variable (F : Road.Facts) (ok : k.Ok) (law : Lawful g) (hz : Good k g z)
include F ok law hz
theorem yields_hash (w : String) (y : List Bytes) : Yields k g (hashAt w y) z (hashOf g w y) := fun m Q q => ⟨fun r z' h => by
  obtain ⟨rfl, e⟩ := (F.asked G k g ok law z hz).2.1 w y r z' h
  show Q (List.ofFn (n := 64) r) m z'
  exact e ▸ q, nofun⟩
theorem yields_g {w : String} (y : List Bytes) (h : label w ≠ label "tie" := by decide) : Yields k g (gAt w y) z (seen g (sh z.2) w y) :=
  fun _ _ q => ⟨fun r z' u => by
    obtain ⟨rfl, rfl⟩ := (F.asked G k g ok law z hz).2.2 w y r z' h u
    exact q, nofun⟩
theorem yields_oracles {p : X α} (h : NoDraw p) : Yields k g (ByteBlame.oracles p) z (eval (oras g) p) := fun m Q q => by
  induction p with
  | ret a => exact q
  | draw p f => exact h.elim
  | ask o f ih =>
    refine ⟨fun r z' u => ?_, nofun⟩
    obtain ⟨rfl, rfl⟩ := (F.asked G k g ok law z hz).1 o r z' u
    exact ih _ (h _) q

theorem Gives.bad {key} (h : Road.Bad g key z) (hQ : ∀ a m' z', Road.Bad g key z' → Q a m' z') : Gives k g p m z Q :=
  Gives.steady (I := fun z => Good k g z ∧ Road.Bad g key z) (fun x z y z' u v =>
    ⟨good_steady F ok law x z y z' u.1 v, u.2.grown (F.frames G k g ok law x z y z' u.1 v).1⟩) ⟨hz, h⟩ fun _ _ _ u => hQ _ _ _ u.2
end MoulinMajority.WithoutKeyFile.Gate
