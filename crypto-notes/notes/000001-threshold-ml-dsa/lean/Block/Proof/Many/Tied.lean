import Block.Proof.Many.Keep
/-! # The game with many keys, the reduction's copy and the game with one key -/
noncomputable section
namespace Block.Many
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {G g : ℕ} {Q : Caps} {bad : ℕ → Prop} {i n : ℕ} {x : Command τ ⊕ In} {s : Option ℕ} {w u : Cfg G Q} {r : Config (scheme Q)} {σ : Type}

/-- The session works on no key other than number `g`. -/
def Free (g : ℕ) (z : Prep × Keys) (o : ℕ) : Prop := ∀ j, j ≠ g → ¬ Ours j z o
theorem Ours.free {z o} (h : Ours g z o) : Free g z o := fun _ ne h' => ne (Ours.unique h' h)
theorem Ours.old {z : Prep × Keys} {sid t N o} (h : Ours g z sid) (nm : z.1.named sid = some (t, N)) (e : t.old = some o) : Ours g z o := by
  cases h with
  | born a => cases a.symm.trans nm; cases e
  | next a b c => cases a.symm.trans nm; cases b.symm.trans e; exact c
structure Near (P : ℕ → Prop) (w : Cfg G Q) (st : ℕ → Machine) (z : World σ) : Prop where
  part : ∀ i o, P o → part (st i) o = part (w.state i) o
  prep : ∀ o, P o → PrepCell o w.shared.1.1 z.1.1
  board : ∀ o, P o → BoardCell o w.shared.2 z.2
  offer : z.2.offer = w.shared.2.offer
  leave : z.2.leave = w.shared.2.leave
namespace Near
variable {P P' : ℕ → Prop} {st : ℕ → Machine} {z : World σ} {ρ : Res × World Keys} (N : Near P w st z)
include N
theorem mono (h : ∀ o, P' o → P o) : Near P' w st z :=
  ⟨fun i o p => N.part i o (h o p), fun o p => N.prep o (h o p), fun o p => N.board o (h o p), N.offer, N.leave⟩
theorem step {D D' nm V} {ρ' : Res × World σ} (E : Both nm i s n (w.state i) (st i) ρ.1.2 ρ'.1.2) (I : InStep D D' s V w.shared z ρ.2 ρ'.2) :
    Near P (next w i n x ρ) (update st i ρ'.1.2) ρ'.2 := by
  refine ⟨fun j o p => ?_, fun o p => ?_, fun o p => ?_, I.right.offer.trans (N.offer.trans I.left.offer.symm),
    I.right.leave.trans (N.leave.trans I.left.leave.symm)⟩
  · by_cases e : j = i
    · subst e; rw [next_self, update_self]; exact E.old (N.part j o p)
    · rw [next_ne e, update_of_ne e]; exact N.part j o p
  · by_cases e : s = some o
    exacts [I.prep o e, (I.left.prep o e).symm.trans ((N.prep o p).trans (I.right.prep o e))]
  · by_cases e : s = some o
    exacts [I.board o e, (I.left.board o e).symm.trans ((N.board o p).trans (I.right.board o e))]
theorem aside (d : Did G Q bad i n x s (w.state i) w.shared ρ)
    (h : ∀ o, s = some o → P o → ρ.1.2 = w.state i ∧ ρ.2.1 = w.shared.1 ∧ BoardCell o w.shared.2 ρ.2.2) : Near P (next w i n x ρ) st z := by
  refine ⟨fun j o p => (N.part j o p).trans ?_, fun o p => .trans (.symm ?_) (N.prep o p), fun o p => .trans (.symm ?_) (N.board o p),
    N.offer.trans d.moved.offer.symm, N.leave.trans d.moved.leave.symm⟩
  · by_cases e : j = i
    · subst e; rw [next_self]
      by_cases e : s = some o
      exacts [by rw [(h o e p).1], (d.edit.1 o e).symm]
    · rw [next_ne e]
  · by_cases e : s = some o
    exacts [by show PrepCell o _ ρ.2.1.1; rw [(h o e p).2.1]; exact .refl, d.moved.prep o e]
  · by_cases e : s = some o
    exacts [(h o e p).2.2, d.moved.board o e]
end Near
structure Tied (bad : ℕ → Prop) (g : ℕ) (w u : Cfg G Q) (r : Config (scheme Q)) : Prop where
  tidy : Tidy bad w
  ulog : u.log = w.log
  unear : Near (¬ Ours g w.shared.1 ·) w u.state u.shared
  unamed : u.shared.1.1.named = w.shared.1.1.named
  ucount : u.shared.1.1.count = w.shared.1.1.count
  uheads : u.shared.2.heads = w.shared.2.heads
  ukey : ∀ j, j ≠ g → u.shared.1.2.key.getD j 0 = w.shared.1.2.key.getD j 0
  unumber : ∀ o, (¬ Ours g w.shared.1 o ∨ ∃ c N, w.shared.1.1.named o = some (.keygen c, N)) → u.shared.1.2.number o = w.shared.1.2.number o
  uruns : ∀ i n, (∀ c sid, w.log.Started i n c → session c = some sid → ¬ Ours g w.shared.1 sid) → (u.state i).runs n = (w.state i).runs n
  rnear : Near (Free g w.shared.1) w r.state r.shared
  rcount : (r.shared.1.1.count.1 = 1 ∧ g < w.shared.1.1.count.1 ∨ r.shared.1.1.count.1 = 0 ∧ w.shared.1.1.count.1 ≤ g) ∧
    r.shared.1.1.count.2 ≤ w.shared.1.1.count.2
  rheads : r.shared.2.heads = []
  rkey : r.shared.1.2 = w.shared.1.2.key.getD g 0
  rruns : ∀ i n, (∀ c, w.log.Started i n c → ∃ sid, session c = some sid ∧ Free g w.shared.1 sid) → (r.state i).runs n = (w.state i).runs n
  rcorrupt : r.log.Corrupt = bad
  rstarted : ∀ i n c, r.log.Started i n c → w.log.Started i n c
  rnoted : ∀ i n y, r.log.Noted i n y → w.log.Noted i n y
  back : ∀ i n c sid, w.log.Started i n c → session c = some sid → Free g w.shared.1 sid →
    ((w.state i).runs n ≠ none → r.log.Started i n c) ∧ ∀ y, w.log.Noted i n y → r.log.Started i n c ∧ r.log.Noted i n y
  rours : ∀ i n y, r.log.Noted i n y → ∃ c sid, w.log.Started i n c ∧ session c = some sid ∧ Ours g w.shared.1 sid
  ucoins : u.shared.1.1.coins = w.shared.1.1.coins
  rcoins : r.shared.1.1.coins.length ≤ w.shared.1.1.coins.length
namespace Tied
variable (H : Tied bad g w u r)
include H
theorem ours {j o} : Ours j u.shared.1 o ↔ Ours j w.shared.1 o :=
  ⟨Ours.mono (fun _ _ => H.unamed ▸ id) fun o c N h => (H.unumber o (.inr ⟨c, N, H.unamed ▸ h⟩)).symm,
    Ours.mono (fun _ _ => H.unamed ▸ id) fun o c N h => H.unumber o (.inr ⟨c, N, h⟩)⟩
theorem meets_copy (R : Runs w.log i n x s) (hs : ∀ sid, s = some sid → ¬ Ours g w.shared.1 sid) :
    Meets (all G Q bad) (all G Q bad) s n (w.state i) (u.state i) w.shared u.shared := by
  refine ⟨fun o e => H.unear.part i o (hs o e), fun sid t N o e nm ot => H.unear.part i o fun h => hs sid e (.next nm ot h),
    H.uruns i n fun c sid st e => hs sid ((R.within c (.inr st)).symm.trans e), fun o e => H.unear.prep o (hs o e),
    fun o e => H.unear.board o (hs o e), H.unear.offer, H.unear.leave, fun o t N e rd nm was => ?_⟩
  have key (v) (a : ¬ Ours g w.shared.1 v) (b : Ours (w.shared.1.2.number v) w.shared.1 v) :
      u.shared.1.2.key.getD (u.shared.1.2.number v) 0 = w.shared.1.2.key.getD (w.shared.1.2.number v) 0 := by
    rw [H.unumber v (.inl a)]; exact H.ukey _ fun e => a (e ▸ b)
  cases t with
  | keygen => exact key o (hs o e) (.born nm rfl)
  | reshare => exact key _ (fun h => hs o e (.next nm rfl h)) (H.tidy.rooted _ (rd _ _ e nm was _ rfl))
  | batch => exact key _ (fun h => hs o e (.next nm rfl h)) (H.tidy.rooted _ (rd _ _ e nm was _ rfl))
theorem meets_real {sid} (R : Runs w.log i n x (some sid)) (hs : Ours g w.shared.1 sid) :
    Meets (all G Q bad) (one Q bad) (some sid) n (w.state i) (r.state i) w.shared r.shared := by
  refine ⟨fun o e => by cases e; exact H.rnear.part i _ (Ours.free hs), fun _ t N o e nm ot => by cases e; exact H.rnear.part i o (Ours.free (Ours.old hs nm ot)),
    H.rruns i n fun c st => ⟨sid, R.within c (.inr st), Ours.free hs⟩, fun o e => by cases e; exact H.rnear.prep _ (Ours.free hs),
    fun o e => by cases e; exact H.rnear.board _ (Ours.free hs), H.rnear.offer, H.rnear.leave, fun o t N e rd nm was => ?_⟩
  cases e
  have key (v) (a : Ours g w.shared.1 v) (b : Ours (w.shared.1.2.number v) w.shared.1 v) :
      r.shared.1.2 = w.shared.1.2.key.getD (w.shared.1.2.number v) 0 := by rw [← Ours.unique a b]; exact H.rkey
  cases t with
  | keygen => exact key _ hs (.born nm rfl)
  | reshare => exact key _ (Ours.old hs nm rfl) (H.tidy.rooted _ (rd _ _ rfl nm was _ rfl))
  | batch => exact key _ (Ours.old hs nm rfl) (H.tidy.rooted _ (rd _ _ rfl nm was _ rfl))
end Tied
end Block.Many
