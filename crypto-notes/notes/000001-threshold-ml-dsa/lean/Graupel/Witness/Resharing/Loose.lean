import Graupel.Witness.Resharing.LooseSpec
import Graupel.Witness.Resharing.Run
/-! # Graupel across resharing: without the test on the number of old signers, the lists give equations on the key -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control hiding Shape Plays Conf Player round request breaker Won Honestly honest_iff sure_wins plays_breaker won
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)}
  {g : (z : Oracles) → z.Ans} {α β : Type} {sized : Bool}

attribute [local irreducible] rings Model.game

/-! ## The game of the variant -/
variable (F C sized) in
def startV (k : Rings L kem) (κ : Keys) (a : Fin (L.t 0 - 1) → RQ) : Config (variant F sized) :=
  ⟨⟨(κ.table, k.1), C.toList.map .corrupt⟩, (start F C k κ a).state, ()⟩
theorem game_eqV (win : Goal (variant F sized) α) (A) : (uncapped F sized).game C win A =
    (rings L kem).via (·.elim) >>= fun k => dealer >>= fun κ => sample (unif _) >>= fun a =>
      (A ((κ.table, k.1), shown C (start F C k κ a).state)).serve (uncapped F sized).answer (startV F C sized k κ a) >>= fun y =>
        win y.1 y.2 := by
  have e : (dealt L).via (fun z => call (Sum.inl z)) =
      dealer >>= fun κ => sample (unif _) >>= fun a => (pure (κ.table, shares κ a) : Prog Oracles Oracles.Ans _) :=
    Hop.via_bind ..
  have e' : (variant F sized).setup = (rings L kem).via (·.elim) >>= fun k => (dealt L).via (fun z => call (Sum.inl z)) >>= fun d =>
      pure ((d.1, k.1), fun s => (cores F k.1 d.1 d.2 s, k.2 s, k.1), ()) := rfl
  simp only [Model.game, Model.play, e', e, LawfulMonad.bind_assoc, pure_bind]
  exact (LawfulMonad.bind_assoc ..).trans ((LawfulMonad.bind_assoc ..).trans (bind_congr fun k => (LawfulMonad.bind_assoc ..).trans (bind_congr fun κ =>
    (LawfulMonad.bind_assoc ..).trans (bind_congr fun a => rfl))))
variable (g) in
def PlaysV (p : Prying F sized α) (w : Config (variant F sized)) (P : α × Config (variant F sized) → Prop) : Prop :=
  Sure g (p.serve (uncapped F sized).answer w) P
theorem PlaysV.bind {p : Prying F sized α} {f : α → Prying F sized β} {w P P'} (h : PlaysV g p w P)
    (h' : ∀ r, P r → PlaysV g (f r.1) r.2 P') : PlaysV g (p >>= f) w P' := sure_serve_bind.2 (Sure.mono h h')
variable (g sized) in
def DoesV (m : (scheme F).State) (x : Given' L kem) (Q : (Output ⊕ Reply kem.CT) × (scheme F).State → Prop) : Prop :=
  Acts F g m.2.2 m.1.seat.2 (loose sized m.1 0 x) m.2.1 fun y => Q (y.1.1, y.1.2, y.2, m.2.2)
theorem answer_stepV {w : Config (variant F sized)} {i} {x : Command (types L kem.EK) ⊕ (variant F sized).In} {Q} (h : DoesV (F := F) g sized (w.state i) x Q) :
    Sure g ((uncapped F sized).answer (.step i 0 x) w) fun r =>
      (¬ (¬ w.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ w.log.Started i 0 t)) ∧ r = (none, w)) ∨ ∃ o n, Q (o, r.2.state i) ∧
        r.1.map (·.1) = some o ∧ r.2.log = w.log.add (.step i 0 x o n) ∧ ∀ j, j ≠ i → r.2.state j = w.state j := by
  rw [Model.answer]
  split_ifs with ok
  swap; · exact .inl ⟨fun u => ok ⟨u.1, trivial, u.2⟩, rfl⟩
  refine sure_skip fun _ => Sure.bind (Sure.serve (g := fun | .inl z => g z | .inr e => e.elim) (P := fun y => ∃ o s, Q (o, s) ∧
    y = ((o, notes (Core.table (w.state i).1).pk o), s)) (by rintro (_ | e); exacts [rfl, e.elim])
    (Sure.via (g := g) (fun _ => sure_call.2 rfl) (sure_map.2 (Sure.mono h fun y u => ⟨_, _, u, rfl⟩)))) ?_
  rintro ⟨_, _⟩ ⟨⟨o, s, u, rfl⟩, rfl⟩
  exact .inr ⟨o, _, (congrArg (fun s => Q (o, s)) (dif_pos rfl)).mpr u, rfl, rfl, fun _ ne => dif_neg ne⟩
/-- The log has the public values pub, the corrupt machines are those of C, and cmd is the only command. -/
structure Plain (pub : Table × (Seat L → kem.EK)) (C : Finset (Seat L)) (cmd : Command (types L kem.EK))
    (w : Log (variant F sized)) : Prop where
  (pub : w.pub = pub) (corrupt : ∀ i, w.Corrupt i ↔ i ∈ C) (started : ∀ i run c, w.Started i run c → c = cmd)
variable {pub : Table × (Seat L → kem.EK)} {cmd : Command (types L kem.EK)} {q : Request L} {x : Number → Given' L kem}
theorem roundV_all {P : Number → Prop} {w : Config (variant F sized)} (inj : Injective q.seat) (h : Plain pub C cmd w.log)
    (good : ∀ k, P k → q.seat k ∉ C) (fresh : ∀ k, (x k).isLeft → ∀ i t, ¬ w.log.Started i 0 t) (u : ∀ k c, x k = .inl c → c = cmd)
    {Q : Number → _ → Prop} (spec : ∀ k, P k → DoesV (F := F) g sized (w.state (q.seat k)) (x k) (Q k)) :
    PlaysV g (roundV F sized q x (univ.filter P).toList) w fun r => Plain pub C cmd r.2.log ∧
      (∀ k, P k → ∃ o, r.1 k = some o ∧ Q k (o, r.2.state (q.seat k)) ∧ True) ∧
      (∀ k, ¬ P k → r.1 k = none ∧ r.2.state (q.seat k) = w.state (q.seat k)) ∧ True := by
  have all (l : List Number) (nd : l.Nodup) (sub : ∀ k ∈ l, P k) {w : Config (variant F sized)} (h : Plain pub C cmd w.log)
      (fresh : ∀ k ∈ l, (x k).isLeft → ∀ t, ¬ w.log.Started (q.seat k) 0 t)
      (spec : ∀ k ∈ l, DoesV (F := F) g sized (w.state (q.seat k)) (x k) (Q k)) : PlaysV g (roundV F sized q x l) w fun r =>
        Plain pub C cmd r.2.log ∧ (∀ k ∈ l, ∃ o, r.1 k = some o ∧ Q k (o, r.2.state (q.seat k)) ∧ True) ∧
        ∀ k ∉ l, r.1 k = none ∧ r.2.state (q.seat k) = w.state (q.seat k) := by
    induction l generalizing w with
    | nil => exact ⟨h, nofun, fun _ _ => ⟨rfl, rfl⟩⟩
    | cons j l ih =>
      obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
      have other {i} (m : i ∈ l) : q.seat i ≠ q.seat j := fun e => out (inj e ▸ m)
      refine Sure.bind (answer_stepV (spec j (.head _))) ?_
      rintro ⟨y, w'⟩ (⟨no, -⟩ | ⟨o, n, v, said, log, same⟩)
      · exact (no ⟨(h.corrupt _).not.2 (good j (sub j (.head _))), fresh j (.head _)⟩).elim
      dsimp only at v said log same
      have began {i run c} (s : w'.log.Started i run c) : w.log.Started i run c ∨ i = q.seat j ∧ x j = .inl c := by
        rw [log] at s
        obtain ⟨o', m', e⟩ := s
        rcases List.mem_cons.1 e with e | e
        · injection e with a _ b; exact .inr ⟨a, b.symm⟩
        · exact .inl ⟨o', m', e⟩
      refine PlaysV.bind (p := roundV F sized q x l) (ih nd (fun i m => sub i (.tail _ m)) (w := w') ⟨log ▸ h.pub, fun i => by
          rw [log, ← h.corrupt]; simp [Log.Corrupt, Log.add], fun _ _ c s => (began s).elim (h.started _ _ _) fun e => u _ c e.2⟩
        (fun i m z c s => (began s).elim (fresh i (.tail _ m) z c) fun e => other m e.1)
        fun i m => same _ (other m) ▸ spec i (.tail _ m)) ?_
      rintro r ⟨sh, a, b⟩
      refine ⟨sh, fun i m => ?_, fun i m => ?_⟩
      · rcases List.mem_cons.1 m with rfl | m
        · exact ⟨o, (update_self ..).trans said, (b i out).2 ▸ v, trivial⟩
        · obtain ⟨o, e, z⟩ := a i m
          exact ⟨o, (update_of_ne (fun e => other m (congrArg _ e)) ..).trans e, z⟩
      · have ne : i ≠ j := fun e => m (e ▸ .head _)
        have z := b i fun z => m (.tail _ z)
        exact ⟨(update_of_ne ne ..).trans z.1, z.2.trans (same _ (inj.ne ne))⟩
  have mem {k} : k ∈ (univ.filter P).toList ↔ P k := by simp
  exact Sure.mono (all _ (nodup_toList _) (fun _ => mem.1) h (fun k _ z => fresh k z _) fun k m => spec k (mem.1 m))
    fun r ⟨a, b, c⟩ => ⟨a, fun k m => b k (mem.2 m), fun k m => c k (mt mem.1 m), trivial⟩

/-! ## The run with any number of old signers -/
variable {k : Rings L kem} {κ : Keys} {a : Fin (L.t 0 - 1) → RQ} {S : Finset Party} {r : L.Place}
theorem action_order (c : Core E L) (e : c.table = κ.table) :
    action (CT := kem.CT) c (.inl (order F κ.table S r)) = some (.start (request F κ.table S r)) := by
  have z (p : L.Place) : Fin.ofNat (L.last + 1) (committee (EK := kem.EK) p).label = p := Fin.ofNat_val_eq_self p
  simp only [action, order, z, e]
  exact if_pos ⟨trivial, trivial⟩
theorem does_startV (later : 0 < r) (inside : ∀ j ∈ S, j.val < L.n 0) (b : Number) (m : In (request F κ.table S r) b) :
    DoesV g false ((start F C k κ a).state ((request F κ.table S r).seat b)) (.inl (order F κ.table S r)) fun z => ∃ u,
      let s : Scene F := ⟨k, κ, a, S, r, fun _ => u⟩
      z.1 = .inr (.greeting (s.nonce b) (marked (s.q.Keyed b) fun c => (s.sent b c).1)) ∧
      s.At z.2 b (.greeted (s.role b) s.tid (s.nonce b)) fun ρ => Lasts (s.ring b) ρ ∧
        ∀ c, s.q.Keyed b c → ρ.sent 0 c = some (s.sent b c) := by
  let q := request F κ.table S r
  let c := cores (E := E) F k.1 κ.table (shares κ a) (q.seat b)
  have act : action (CT := kem.CT) c (.inl (order F κ.table S r)) = some (.start q) := by
    have z (p : L.Place) : Fin.ofNat (L.last + 1) (committee (EK := kem.EK) p).label = p := Fin.ofNat_val_eq_self p
    simp only [action, order, z]
    exact if_pos ⟨rfl, trivial⟩
  have role : c.role q = some b := by
    rcases m with m | m
    · have e : q.seat b = (0, b.party) := Prod.ext (if_pos m.1) rfl
      exact (if_pos ⟨congrArg (·.1) e, m.2, by simp only [c, cores, e, if_true]; rfl⟩).trans (congrArg some (old_party m.1))
    · have e : q.seat b = (r, b.party) := Prod.ext (if_neg m.1.not_gt) rfl
      have ne : (q.seat b).1 ≠ 0 := e ▸ later.ne'
      exact (if_neg fun u => ne u.1).trans ((if_pos ⟨congrArg (·.1) e, m.2, by simp only [c, cores, if_neg ne]; rfl⟩).trans
        (congrArg some (new_party m.1)))
  show Acts F g k.1 b.party (loose false c 0 _) _ _
  simp only [loose, act]
  rw [if_pos ⟨inside, nofun, later⟩, role]
  exact Acts.next (acts_greet q b) fun y ⟨u, e, l⟩ =>
    ⟨u, congrArg Sum.inr (congrArg Prod.fst e), y.2, congrArg (·, y.2, k.1) (congrArg Prod.snd e), l⟩
def share' (m : (scheme F).State) : RQ := (Core.held m.1).elim 0 (·.secrets.share)
theorem plays_listing (later : 0 < r) (inside : ∀ j ∈ S, j.val < L.n 0) (good : ∀ b, In (request F κ.table S r) b →
    (request F κ.table S r).seat b ∉ C) (m : Matched k) :
    PlaysV g (listing F false (κ.table, k.1) S r) (startV F C false k κ a) fun y =>
      Plain (κ.table, k.1) C (order F κ.table S r) y.2.log ∧ ∃ u, let s : Scene F := ⟨k, κ, a, S, r, u⟩
        y.1 = ((s.rid, marked (·.val < L.n r) s.bytes), marked (·.val < L.n r) fun i => s.list g (point i)) ∧
        ∀ j : Party, share' (F := F) (y.2.state (0, j)) = shares κ a j := by
  have inj : Injective (request F κ.table S r).seat := seat_inj later.ne
  have unused {i run t} : ¬ (startV F C false k κ a).log.Started i run t := fun ⟨_, _, e⟩ => by simp [startV] at e
  unfold listing
  refine PlaysV.bind (roundV_all (cmd := order F κ.table S r) inj ⟨rfl, fun i => by simp [Log.Corrupt, startV],
    fun _ _ _ s => (unused s).elim⟩ good (fun _ _ _ _ => unused) (fun _ _ e => (Sum.inl.inj e).symm) (does_startV (C := C) later inside)) ?_
  rintro ⟨y, w₁⟩ ⟨sh, yes, no₁, -⟩
  dsimp only at sh no₁
  choose! o said u e₁ using fun b m => (yes b m).imp fun o v => And.intro v.1 v.2.1
  clear yes
  let s : Scene F := ⟨k, κ, a, S, r, u⟩
  have msg {P : Number → Prop} {x : Number → Msg kem.CT} {w : Config (variant F false)}
      {Q : Number → (Output ⊕ Reply kem.CT) × (scheme F).State → Prop}
      (sh : Plain (κ.table, k.1) C (order F κ.table S r) w.log) (sub : ∀ b, P b → In s.q b)
      (spec : ∀ b, P b → Does (F := F) g (w.state (s.q.seat b)) (.inr (.inr (x b))) (Q b)) := roundV_all (g := g) (P := P) (Q := Q)
    (x := fun b => .inr (.inr (x b))) inj sh (fun b n => good b (sub b n)) nofun nofun fun b n => by exact spec b n
  have y₁ (b) (n : In s.q b) : y b = some (.inr (.greeting (s.nonce b) (marked (s.q.Keyed b) fun c => (s.sent b c).1))) :=
    (said b n).trans (congrArg some (e₁ b n).1)
  have nonces : (fun b => nonceIn (y b)) = marked (In s.q) s.nonce := funext fun b => by
    by_cases n : In s.q b
    · rw [y₁ b n, marked_pos n]; rfl
    · rw [(no₁ b n).1, marked_neg n]; rfl
  have caps (b) (n : In s.q b) : (fun c => capsulesIn (y c) b) = marked (s.q.Keyed b) fun c => (s.sent c b).1 := funext fun c => by
    by_cases v : In s.q c
    · rw [y₁ c v]
      show marked (s.q.Keyed c) (fun b => (s.sent c b).1) b = _
      by_cases x : s.q.Keyed b c
      · rw [marked_pos (keyed_symm n x), marked_pos x]
      · rw [marked_neg (mt (keyed_symm v) x), marked_neg x]
    · rw [(no₁ c v).1, marked_neg fun x : s.q.Keyed b c => v (x.2.symm.imp_left (·.1))]; rfl
  dsimp only
  rw [nonces]
  -- round 2
  refine PlaysV.bind (msg (Q := fun b z => z.1 = .inr (.tags (s.tags b s.q.Old .joined s.rid fun _ => b)) ∧
      s.At z.2 b (.joined (s.role b) s.rid) (s.Linked b)) sh (fun _ => id) fun b n => by
    rw [caps b n]
    exact Scene.does_msg (s := s) (e₁ b n).2 fun ρ l => Sure.mono (acts_join (Scene.put_run ..) on_marked (marked_pos n) l.2)
      fun z ⟨e, l', d⟩ => have k : s.Linked b z.2 := ⟨⟨l'.1.trans l.1.1, l'.2.1.trans l.1.2.1, l'.2.2.trans l.1.2.2⟩,
          fun c v => (d c v).trans (by rw [l.1.1]; rfl)⟩
        ⟨by rw [e, ← k.tags]; rfl, z.2, by rw [e, Scene.put_put]; rfl, k⟩) ?_
  rintro ⟨y, w₂⟩ ⟨sh, yes₂, no₂, sub₂⟩
  dsimp only at sh yes₂ no₂ sub₂ ⊢
  have y₂ (b) (n : In s.q b) := said_of (yes₂ b n)
  -- round 3
  refine PlaysV.bind (msg (Q := fun b z => z.1 = .inr (.points (fun i => if i ∈ low (L.t r) then none else
      (marked (·.val < L.n r) (s.stream b.party) i).map (s.dealt b.party (point i) + ·)) (s.tags b s.q.New .dealt s.rid fun _ => b)) ∧
      s.At z.2 b .idle (s.Linked b))
      sh (fun _ => .inl) fun b n => by
    rw [Scene.relayed (s := s) m (.inl n) n (fun _ => id) (fun c v => (y₂ c v).1) fun c v => (no₂ c v).1]
    refine Scene.does_gets (y₂ b (.inl n)).2 fun ρ l => ?_
    have := acts_deal (F := F) (g := g) (ek := k.1) (i := b.party) (ρ := ρ) (Scene.put_run (s.core b) (.joined (s.role b) s.rid)) n.1
    rw [l.tags, l.tags] at this
    have str : marked (·.val < L.n r) (fun j => streamAt F ρ 0 b (newNo j) s.rid (j ∉ low (L.t r))) =
        marked (·.val < L.n r) (s.stream b.party) := funext fun j => by
      unfold marked
      split_ifs with v
      · beta_reduce
        rw [streamAt, l.2 _ ⟨fun e : newNo j = b => (new_high j).not_gt (e ▸ n.1), .inl (new_iff.2 v)⟩, Scene.stream, old_party n.1]
      · rfl
    have own : ((s.core b).put 0 (.joined (s.role b) s.rid)).held.elim 0 (·.secrets.share) = shares κ a b.party := by
      show (if (s.q.seat b).1 = 0 then _ else _ : Option (State E)).elim _ _ = _
      rw [if_pos (show (s.q.seat b).1 = 0 from if_pos n.1)]; rfl
    have coin : F.prf (coinAt ρ b.party b) (.draw b (u b) .blinds s.rid) = s.blinds b.party := by
      rw [l.1.coin, Scene.blinds, old_party n.1]
    dsimp only at this
    rw [own] at this
    unfold Scene.dealt
    exact coin ▸ str ▸ this) ?_
  rintro ⟨y, w₃⟩ ⟨sh, yes₃, no₃, sub₃⟩
  dsimp only at sh yes₃ no₃ sub₃ ⊢
  have y₃ (b) (n : s.q.Old b) := said_of (yes₃ b n)
  have apart {b} (n : s.q.New b) : ¬ s.q.Old b := fun v => n.1.not_gt v.1
  -- round 4
  refine PlaysV.bind (msg (Q := fun b z => z.1 = .inr (.bytes (s.bytes b.party)) ∧
      s.At z.2 b (.added (s.role b) s.rid (s.total (point b.party)) (s.bytes b.party)) (s.Linked b))
      sh (fun _ => .inr) fun b n => by
    have got : (fun j => pointsIn (y (oldNo j)) b.party) = marked (fun j => j ∈ S ∧ ¬ b.party ∈ low (L.t r))
        fun j => s.dealt j (point b.party) + s.stream j b.party := funext fun j => by
      by_cases v : j ∈ S
      · rw [(y₃ _ (old_iff.2 v)).1, party_old]
        by_cases x : b.party ∈ low (L.t r)
        · exact (if_pos x).trans (marked_neg fun e => e.2 x).symm
        · exact (if_neg x).trans (by rw [marked_pos n.2, marked_pos ⟨v, x⟩]; rfl)
      · rw [(no₃ _ (mt old_iff.1 v)).1, marked_neg fun e => v e.1]; rfl
    rw [got, Scene.passed (s := s) m (.inr n) n (fun _ => .inl) (fun c v => congrArg tagsIn (y₃ c v).1) fun c v => (no₃ c v).1]
    refine Scene.does_gets ((no₃ b (apart n)).2 ▸ (y₂ b (.inr n)).2) fun ρ l => ?_
    have := acts_add (F := F) (g := g) (ek := k.1) (i := b.party) (ρ := ρ) (Scene.put_run (s.core b) (.joined (s.role b) s.rid)) n.1
      (x := marked (fun j => j ∈ S ∧ ¬ b.party ∈ low (L.t r)) fun j => s.dealt j (point b.party) + s.stream j b.party) on_marked
    have coin : F.prf (coinAt ρ b.party b) (.draw b (u b) .bytes s.rid) = s.bytes b.party := by
      rw [l.1.coin, Scene.bytes, new_party n.1]
    rw [l.tags] at this
    dsimp only [Scene.role] at this
    rw [coin, sum_congr rfl (g := fun j => s.dealt j (point b.party)) fun j v => ?_] at this
    · exact this
    have ne : oldNo j ≠ b := fun e => n.1.not_gt (e ▸ j.2)
    have str (d) : streamAt F ρ 0 b (oldNo j) s.rid (@decide (¬ b.party ∈ low (L.t s.q.new)) d) = s.stream j b.party := by
      rw [streamAt, l.2 _ ⟨ne, .inr ⟨old_iff.2 v, n.1⟩⟩, Scene.stream, new_party n.1, Scene.key_symm m ne, min_comm, max_comm]; congr
    rw [str]
    by_cases x : b.party ∈ low (L.t r)
    · exact (if_pos x).trans ((curve_low _ _ x).trans (by rw [marked_pos n.2]; rfl)).symm
    · rw [marked_pos ⟨v, x⟩]; exact (if_neg x).trans (add_sub_cancel_right ..)) ?_
  rintro ⟨y, w₄⟩ ⟨sh, yes₄, no₄, sub₄⟩
  dsimp only at sh yes₄ no₄ sub₄ ⊢
  have y₄ (b) (n : s.q.New b) := said_of (yes₄ b n)
  have listed {γ : Type} {y : Number → Said kem.CT} {f : Said kem.CT → Option γ} {v : Party → γ} (none' : f none = none)
      (yes : ∀ b, s.q.New b → f (y b) = some (v b.party)) (no : ∀ b, ¬ s.q.New b → y b = none) :
      (fun i => f (y (newNo i))) = marked (·.val < L.n r) v := funext fun i => by
    by_cases x : i.val < L.n r
    · rw [yes _ (new_iff.2 x), party_new, marked_pos x]
    · rw [no _ (mt new_iff.1 x), none', marked_neg x]
  rw [listed (f := bytesIn) rfl (fun b n => congrArg bytesIn (y₄ b n).1) fun b n => (no₄ b n).1]
  -- round 5
  refine PlaysV.bind (msg (Q := fun b z => z.1 = .inr (.tags (s.tags b s.q.New .weights s.view fun _ => b)) ∧
      s.At z.2 b (.weighed (s.role b) s.rid s.view (s.total (point b.party)) (s.weights g)) (s.Linked b))
      sh (fun _ => .inr) fun b n => Scene.does_gets (y₄ b n).2 fun ρ l =>
        l.tags .. ▸ acts_weigh (Scene.put_run ..) on_marked (marked_pos n.2)) ?_
  rintro ⟨y, w₅⟩ ⟨sh, yes₅, no₅, sub₅⟩
  dsimp only at sh yes₅ no₅ sub₅ ⊢
  have y₅ (b) (n : s.q.New b) := said_of (yes₅ b n)
  -- round 6
  refine PlaysV.bind (msg (Q := fun b z => z.1 = .inr (.list (s.list g (point b.party))) ∧
      s.At z.2 b (.listed (s.role b) s.rid s.view (s.total (point b.party)).1 (s.list g (point b.party))) (s.Linked b))
      sh (fun _ => .inr) fun b n => by
    rw [Scene.relayed (s := s) m (.inr n) n (fun _ => .inr) (fun c v => (y₅ c v).1) fun c v => (no₅ c v).1]
    exact Scene.does_gets (y₅ b n).2 fun ρ l => l.tags .. ▸ acts_list (Scene.put_run ..)) ?_
  rintro ⟨y, w₆⟩ ⟨sh, yes₆, no₆, sub₆⟩
  dsimp only at sh yes₆ no₆ sub₆ ⊢
  have y₆ (b) (n : s.q.New b) := said_of (yes₆ b n)
  refine ⟨sh, u, congrArg _ (listed (f := listIn) (v := fun i => s.list g (point i)) rfl (fun b n => congrArg listIn (y₆ b n).1)
    fun b n => (no₆ b n).1), fun j => ?_⟩
  have e : (0, j) = s.q.seat (oldNo j) := (seat_old (q := s.q) j).symm
  have low : ¬ s.q.New (oldNo j) := fun v => v.1.not_gt j.2
  have core : (s.core (oldNo j)).held.elim 0 (·.secrets.share) = shares κ a j := by rw [Scene.core, ← e]; rfl
  have still : w₆.state (s.q.seat (oldNo j)) = w₃.state (s.q.seat (oldNo j)) :=
    (no₆ _ low).2.trans ((no₅ _ low).2.trans (no₄ _ low).2)
  rw [e, still]
  by_cases v : s.q.Old (oldNo j)
  · obtain ⟨ρ, e', -⟩ := (y₃ _ v).2
    exact (congrArg share' e').trans core
  · have n : ¬ In s.q (oldNo j) := fun x => x.elim v low
    exact (congrArg share' ((no₃ _ v).2.trans ((no₂ _ n).2.trans (no₁ _ n).2))).trans core

/-! ## The claims -/
theorem parity_eq {table : Table} {w : Weights} {x : RQ} (hw : ∀ l k, |w l k| ≤ 128)
    (short : ∀ z k, Near 42200 (coefficients ((zeroRow table z).1 + (zeroRow table z).2 * x) k)) (u : BlindBytes) (l) :
    (listOf table w (x, 0) l + 2 * (blind u : ZQ)).valMinAbs % 2 = (listOf table w (x, 0) l).valMinAbs % 2 := by
  have small := list_small short hw (S := ∅) (by simp) (fun _ _ => u) l
  rw [sum_empty] at small
  have b := blind_le u
  rw [(ZMod.valMinAbs_spec _ ((listOf table w (x, 0) l).valMinAbs + 2 * blind u)).2 ⟨by push_cast; rfl, ?_⟩]
  · omega
  have q : (2 : ℤ) ^ 88 ≤ (_root_.Graupel.Q : ℕ) := by norm_num [_root_.Graupel.Q, primes, Fin.prod_univ_succ]
  rw [abs_lt] at small; rw [abs_le] at b
  exact ⟨by omega, by omega⟩
theorem protects {w : Log (variant F sized)} (h : Plain pub {((0 : L.Place), (1 : Party))} (order F κ.table S r) w) (two : L.t 0 = 2)
    (later : 0 < r) (pos : 0 < L.t r) : (uncapped F sized).Protects w true ⟨w.pub.1.pk, committee 0⟩ := by
  have bad (k c) : ¬ (uncapped F sized).Honest w k c → c = (0, 1) := by
    simpa [Model.Honest, Log.Party, variant, scheme, uncapped] using fun u => mem_singleton.1 ((h.corrupt c).1 u)
  have zero (key) : (uncapped F sized).Fit w ⟨key, committee 0⟩ := (card_le_one.2 fun a ha b hb =>
    (bad _ _ (mem_filter.1 ha).2).trans (bad _ _ (mem_filter.1 hb).2).symm).trans_lt (show 1 < L.t 0 by omega)
  have new (key) : (uncapped F sized).Fit w ⟨key, committee r⟩ := (card_eq_zero.2 (filter_eq_empty_iff.2 fun c m u =>
    later.ne ((congrArg Prod.fst (bad _ _ u)).symm.trans (mem_filter.1 m).2.1))).trans_lt pos
  refine ⟨.inl rfl, fun k l => ?_⟩
  induction l with
  | first => exact zero _
  | next _ s ih =>
    obtain ⟨aux, s⟩ := s
    by_contra no
    refine (ih.trans_le (le_trans s (card_le_card fun c m => mem_filter.2 ((mem_filter.1 m).imp_right fun u =>
      u.resolve_left fun ⟨i, _, run, v⟩ => no ?_)))).false
    rw [(Command.reshare.inj (h.started _ _ _ v)).2.1]
    exact new _
/-- With the test, no machine takes up a request with too few signers. -/
theorem roundV_idle (small : #S < L.t 0) (l : List Number) {w : Config (variant F true)}
    (hx : ∀ k, x k = .inl (order F κ.table S r) ∨ ∃ y, x k = .inr (.inr y))
    (h : ∀ s, (w.state s).1.runs 0 = .idle ∧ (w.state s).1.table = κ.table) :
    PlaysV g (roundV F true q x l) w fun y => (∀ s, (y.2.state s).1.runs 0 = .idle ∧ (y.2.state s).1.table = κ.table) ∧
      ∀ k, listIn (y.1 k) = none := by
  induction l generalizing w with
  | nil => exact ⟨h, fun _ => rfl⟩
  | cons j l ih =>
    refine Sure.bind (answer_stepV (Q := fun z => z = (.inr .refused, w.state (q.seat j))) ?_) ?_
    · unfold DoesV loose
      rcases hx j with e | ⟨y, e⟩ <;> rw [e]
      · rw [action_order _ (h _).2]
        dsimp only
        rw [if_neg fun u => small.not_ge (u.2.1 rfl)]
        exact rfl
      · simp only [action, Core.step, advance, (h _).1]
        exact rfl
    rintro ⟨y, w'⟩ (⟨-, e⟩ | ⟨o, n, v, said, -, same⟩)
    · cases e
      refine PlaysV.bind (p := roundV F true q x l) (ih h) fun r u => ⟨u.1, fun k => ?_⟩
      by_cases e : k = j
      · subst e; show listIn (update r.1 k _ k) = none; rw [update_self]; rfl
      · exact (congrArg listIn (update_of_ne e ..)).trans (u.2 k)
    · obtain ⟨rfl, e'⟩ := Prod.mk.inj v
      refine PlaysV.bind (p := roundV F true q x l) (ih (w := w') fun s => ?_) fun r u => ⟨u.1, fun k => ?_⟩
      · by_cases e : s = q.seat j
        exacts [e ▸ e' ▸ h _, same s e ▸ h s]
      by_cases e : k = j
      · subst e; show listIn (update r.1 k _ k) = none; rw [update_self]; exact congrArg listIn said
      · exact (congrArg listIn (update_of_ne e ..)).trans (u.2 k)
theorem leaks : Leaks := fun E L kem F r fits two opened later => by
  refine ⟨?_, ?_, chance_zero _ fun g => ?_⟩
  · have e : loose (E := E) (L := L) (kem := kem) true = Core.step := by
      funext c n x
      unfold loose Core.step
      cases action c x with
      | none => rfl
      | some y => cases y; exacts [rfl, if_congr (by simp only [Request.Admits, true_implies]) rfl rfl, rfl]
    unfold variant
    rw [e]
    rfl
  · have one := chance_one Oracles.dist (p := (rings L kem).via (·.elim) >>= fun _ => pure True) fun _ => sure_skip fun _ => trivial
    have three := long_le (L := L) (kem := kem) E
    show _ ≤ Env.Pr _ (Model.game ..)
    rw [game_eqV]
    refine le_trans (by linarith) (sub_le_iff_le_add.2 (Live.random_le Oracles.dist (p := (rings L kem).via (·.elim) >>= fun _ => pure True)
      (p'' := (rings L kem).via (·.elim) >>= fun _ => dealer >>= fun κ => pure (¬ Short κ)) fun g => Live.fixed_le
      ((sure_rings (g := g) opened).mono fun k m => ?_)))
    refine (PMF.coe_le_one ..).trans ((Live.fixed_one (p := dealer >>= fun _ => pure True) (sure_skip fun _ => trivial)).ge.trans
      (Live.fixed_le (sure_all _ fun κ => (PMF.coe_le_one ..).trans ?_)))
    by_cases short : Short κ
    swap; · rw [Live.fixed_one (p := pure (¬ Short κ)) short]; exact le_add_self
    refine le_trans (Live.fixed_one ?_).ge le_self_add
    refine fun a _ => (sure_bind (p := Prog.serve _ _ _)).2 ?_
    have room : 2 ≤ L.n 0 := two ▸ (fits.2 0).2.1
    refine PlaysV.bind (plays_listing later (fun j m => by rw [mem_singleton.1 m]; exact (by omega : 0 < L.n 0)) (fun b n => ?_) m) ?_
    · rcases n with n | n
      · rw [← old_party n.1, seat_old, mem_singleton.1 n.2]; simp
      · rw [← new_party n.1, seat_new]; exact fun u => later.ne' (congrArg Prod.fst (mem_singleton.1 u))
    rintro ⟨_, w⟩ ⟨sh, u, rfl, held⟩
    let s : Scene F := ⟨k, κ, a, {0}, r, u⟩
    have fit := fits.2 r
    have low : Low (L.t r) s.total := low_sum fun _ _ => low_curve fit.1 _ _
    have key : ∑ j ∈ ({0, 1} : Finset Party), lagrange {0, 1} j • shares κ a j = ringElement κ.ok :=
      (low_dealt (fits.2 0).1 (ringElement κ.ok) a {0, 1} two.le 0).trans
        (add_eq_left.2 (sum_eq_zero fun _ _ => by rw [zero_pow (Nat.succ_ne_zero _)]; exact zero_smul ZQ (a _)))
    have l₀ : lagrange {0, 1} 0 = 2 := by
      rw [lagrange, show ({0, 1} : Finset Party).erase 0 = {1} by decide, prod_singleton]
      have : Ring.inverse (-1 : ZQ) = -1 := Ring.inverse_unit (-1)
      norm_num [this]
    have l₁ : lagrange {0, 1} 1 = -1 := by
      rw [lagrange, show ({0, 1} : Finset Party).erase 1 = {0} by decide, prod_singleton]
      norm_num
    have zero : s.total 0 = (shares κ a 0, fun l => (blind (s.blinds 0 l) : ZQ)) := by
      simp only [Scene.total, Scene.dealt, curve_zero, s, sum_singleton, lagrange, erase_singleton, prod_empty, one_smul]
    have value : ∑ j with j.val < L.t r, basis point {j | j.val < L.t r} 0 j •
        (marked (·.val < L.n r) (fun i => s.list g (point i)) j).getD 0 = listOf κ.table (s.weights g) (s.total 0) :=
      (low.lists fit.1 κ.table (s.weights g)).first fit.2.1 fit.2.2 (fun j x => by rw [marked_pos (x.trans_le fit.2.1)]; rfl) 0
    have split (i) : 2 * listOf κ.table (s.weights g) (s.total 0) i - listOf κ.table (s.weights g) (shares κ a 1, 0) i =
        listOf κ.table (s.weights g) (ringElement κ.ok, 0) i + 2 * (blind (s.blinds 0 i) : ZQ) := by
      have e : (ringElement κ.ok, (0 : Values)) = (2 : ZQ) • (shares κ a 0, 0) - (shares κ a 1, 0) := by
        rw [← key, sum_pair (by decide), l₀, l₁]
        exact Prod.ext ((congrArg ((2 : ZQ) • shares κ a 0 + ·) (neg_one_smul ZQ (shares κ a 1))).trans
          (sub_eq_add_neg ((2 : ZQ) • shares κ a 0) (shares κ a 1)).symm) (by simp)
      have b : listOf κ.table (s.weights g) (s.total 0) i = listOf κ.table (s.weights g) (shares κ a 0, 0) i + blind (s.blinds 0 i) := by
        rw [zero]; simp only [listOf, Pi.zero_apply, zero_add, add_zero, add_comm]
      rw [b, e, listOf_eq _ _ (_ - _), map_sub, map_smul, listOf_eq _ _ (shares κ a 0, 0), listOf_eq _ _ (shares κ a 1, 0)]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have opens : Reshare.opened (fun s => (w.state s).1) 0 {0, 1} = ringElement κ.ok :=
      (sum_congr rfl fun j _ => congrArg _ (held j)).trans key
    have first : (marked (·.val < L.n r) (fun i => s.list g (point i)) 0).isSome := by
      rw [marked_pos (show (0 : Party).val < L.n r from fit.1.trans_le fit.2.1)]; rfl
    show Sure g (parities F false (if _ then _ else _) w) id
    rw [if_pos first]
    refine ⟨protects sh two later fit.1, fun i => ?_⟩
    rw [show w.log.pub = _ from sh.pub, opens]
    refine Eq.trans (congrArg (fun v : ZQ => v.valMinAbs % 2) ?_) (parity_eq (fun l j => ?_) short (s.blinds 0 i) i)
    · exact Eq.trans (by rw [← value]; simp only [shown, mem_singleton, if_true]; rfl) (split i)
    · have := (g (.inr (s.rid, marked (·.val < L.n r) s.bytes)) l j).2
      simp only [centred, abs_le]; omega
  · rw [game_eqV]
    refine sure_skip fun k => sure_skip fun κ a _ => (sure_bind (p := Prog.serve _ _ _)).2 ?_
    have small : #({0} : Finset Party) < L.t 0 := by rw [two]; decide
    have step {x l w} (hx) (h) := roundV_idle (F := F) (g := g) (κ := κ) (r := r) (q := request F κ.table {0} r) (x := x) (w := w)
      small l hx h
    refine PlaysV.bind (P := fun y => y.1.2 0 = none) ?_ ?_
    · unfold listing
      exact (step (fun _ => .inl rfl) fun _ => ⟨rfl, rfl⟩).bind fun _ h => (step (fun _ => .inr ⟨_, rfl⟩) h.1).bind fun _ h =>
        (step (fun _ => .inr ⟨_, rfl⟩) h.1).bind fun _ h => (step (fun _ => .inr ⟨_, rfl⟩) h.1).bind fun _ h =>
        (step (fun _ => .inr ⟨_, rfl⟩) h.1).bind fun _ h => (step (fun _ => .inr ⟨_, rfl⟩) h.1).bind fun _ h => h.2 _
    rintro ⟨⟨z, l⟩, w⟩ e
    show Sure g (parities F true (if _ then _ else _) w) Not
    rw [if_neg (by rw [show l 0 = none from e]; nofun)]
    exact id
end Graupel.Reshare.Control
