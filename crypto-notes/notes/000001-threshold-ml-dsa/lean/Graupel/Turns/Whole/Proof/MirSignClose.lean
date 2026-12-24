import Graupel.Proof.Top.MirSignClose
import Graupel.Turns.Count.Proof.Guess
import Graupel.Turns.Whole.Proof.MirSignBase
open Common Common.Hop Graupel.Proof
/-! Graupel with tokens: step R3 keeps the relation. -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror
export Graupel.Mirror (lockHalf)
open Classical Finset Function Common
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (seals handle position hashOf val_yields val_call)
open Graupel.Proof.Whole (setAt setAt_ne setAt_same)
open Graupel.Proof.Sign (Yields)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party}
variable {α β γ : Type} {w w' : Under E Z C} {l : Seen E}

section
variable {s : State E} {r : ℕ} {t rid view live v'}
theorem step_told (h : s.run r = .told t rid view live) : step Z s r (.values v') =
    if ¬ s.Alive rid then pure (.refused, s) else if ¬ On (fun a => (live a).isSome) v' then
      pure (.dropped, (s.put r .idle).store rid .dropped) else
    old (hash (.values view v')) >>= fun view' =>
    each 56 (fun a => ((live a).bind fun k => (v' a).bind fun v => some (k, v)).elim (pure none) fun k =>
      some <$> shareLock s.secrets t.signers rid view' a k) >>= fun y =>
    pure (.locks fun a => (y a).map (·.1),
      s.put r (.locked t rid view' fun a => (live a).bind fun k => (y a).bind fun z => some (k, z.2))) := by
  simp only [step, h]; rfl
theorem thin_told (g) (h : s.run r = .told t rid view live) : thin (Z := Z) (C := C) F s g r (.values v') =
    if ¬ s.Alive rid then pure (.refused, s, g) else if ¬ On (fun a => (live a).isSome) v' then
      pure (.dropped, (s.put r .idle).store rid .dropped, g) else
    own (old (hash (.values view v'))) >>= fun view' => along live (fun a _ => wide (.close (g.batch rid) a v')) >>= fun y =>
    pure (.locks fun a => (y a).map fun v π => if π.val < lockLength #t.signers then topBits (v π) else 0,
      s.put r (.locked t rid view' fun a => (live a).map (·, 0)), g) := by
  simp only [thin, h]
end
variable (F) in
/-- What step R3 hashes last for the lock. -/
def lockInput (i : Party) (tb : Table) (a : Attempt) (b : E.Block) (c : Challenge) (v' : Fin P4) : HashInput E :=
  .lock (F.hash (.inl (.ciphertext (E.valueAt i tb b a.position c)))) fun j => F.hash (.inl (.half (lockHalf i tb a b c v' j)))
/-- The bits that step R3 sends for one attempt. -/
def lockOf (p : Secrets) (A : Finset Party) (a : Attempt) (k : Kept E) (c : Challenge) (v' : Fin P4) (B : Fin 5 → LockMatrix)
    (tk : Token #A) (u : LockPlace → NoiseBytes) (v : LockShare) : LockBits :=
  fun π => if π.val < lockLength #A then topBits (smudge E .lock (2 ^ 11) (lockValues p A B (fun j => E.switch p.id p.table j
    (E.lockInput p.id p.table k.block a.position c v' j)) π) (u π) + (16 * ownPlaces A p.id tk π : ℕ) + v π) else 0
theorem shareLock_eq (p : Secrets) (A rid view a) (k : Kept E) (ct c v') : shareLock p A rid view a ((k, ct, c), v') =
    old (hash (.ciphertext (E.valueAt p.id p.table k.block a.position c))) >>= fun h₀ =>
    old (each 5 fun j => hash (.half (lockHalf p.id p.table a k.block c v' j))) >>= fun hs =>
    old (hash (.lock h₀ hs)) >>= fun h => old (each 5 fun j => oracle (.lockMatrix rid a ct (lockTag j v'))) >>= fun B =>
    new (.prf p.id (.token p.id k.string #A ⟨view, a, h⟩)) >>= fun tk => old (coins p k.string .lockNoise ⟨view, a, h⟩) >>= fun u =>
    old (pad p A .lock ⟨view, a, h⟩) >>= fun v => pure (lockOf p A a k c v' B tk u v, tk) := rfl
theorem avg_lock (n : ℕ) (a : Attempt) {m : ℕ} (h : m ≤ 64 * 256) (Y : (Fin m → ℤ) → ℝ≥0∞) (i s x) :
    avg (PrfInput.dist (.coins i s .lockNoise x)) (fun u => Y fun π => Noise.lock.value (u (π.castLE h))) =
      avg (Up.Tokens.Draws.dist (n, a, .noise .lock m)) Y := by
  refine Eq.trans ?_ (congrArg (avg · Y) (Text.decodes_le .place nofun (N := 64 * 256) h))
  rw [Hyb.avg_map]
  refine congrArg _ (funext fun u => congrArg Y (funext fun π => ?_))
  unfold Text.chained
  rw [Text.ofNat_lt π h]; rfl
theorem length_le (A : Finset Party) : lockLength #A ≤ 64 * 256 := by
  have : #A ≤ 128 := (card_le_univ A).trans_eq (Fintype.card_fin 128)
  by_cases h : 2 ≤ #A
  · exact (length_holds _ h this).1.trans (by norm_num)
  · obtain e | e : #A = 0 ∨ #A = 1 := by omega
    all_goals rw [e]; decide +kernel
/-- A change of one attempt that leaves the commitments' seeds as they are. -/
theorem Near.quiet {n : ℕ} {a : Attempt} {y} (mem : w'.mem = w.mem.put n a y)
    (drawn : ∀ m b u, m ≠ n ∨ b ≠ a → w'.drawn (m, b, u) = w.drawn (m, b, u)) (lots : w'.lots = w.lots) : Near w w' n (· = a) := by
  refine ⟨⟨by rw [mem]; rfl, by rw [mem]; rfl, fun m ne => ⟨by rw [mem]; rfl, by rw [mem]; rfl, ?_, fun b u => drawn m b u (.inl ne)⟩,
    by rw [mem]; rfl, fun _ _ _ _ => by rw [lots]⟩, by rw [mem]; rfl, by rw [mem]; rfl,
    fun b ne => ⟨⟨?_, fun u => drawn n b u (.inr ne)⟩, fun _ _ => by rw [lots]⟩⟩
  · rw [mem]; exact update_of_ne ne ..
  · rw [mem]; exact (congrFun (update_self ..) b).trans (update_of_ne ne ..)
namespace Ground
variable {G : Ground F Z C} {p : Secrets}
theorem Sim.mapLeft {a : Code E α} {b : Mixed (E := E) Z C β} {f : α → γ} {P : γ → Seen E → β → Under E Z C → Prop}
    (h : G.Sim p a b l w fun x => P (f x)) : G.Sim p (f <$> a) b l w P := fun X Y d e => by
  rw [val_map]; exact h _ Y (fun x => d (f x)) fun x => e (f x)
/-- The left side hashes n inputs in turn, and lists them. -/
theorem Sim.hashEach {b : Mixed (E := E) Z C β} {P : α → Seen E → β → Under E Z C → Prop} {n : ℕ}
    (x : Fin n → HashInput E) : ∀ {k : (Fin n → Digest) → Code E α} {l : Seen E},
    (∀ l', l ⊆ l' → (∀ j, .inl (x j) ∈ l') → G.Sim p (k fun j => F.hash (.inl (x j))) b l' w P) →
      G.Sim p (old (_root_.Common.each n fun j => Graupel.hash (x j)) >>= k) b l w P := by
  induction n with
  | zero =>
    intro k l h
    have := h l (List.Subset.refl _) (·.elim0)
    rw [show (fun j => F.hash (.inl (x j))) = Fin.elim0 from funext (·.elim0)] at this
    exact this
  | succ n ih =>
    intro k l h
    rw [_root_.Common.each, old_bind, LawfulMonad.bind_assoc]
    refine .hash fun _ => ?_
    rw [old_bind, LawfulMonad.bind_assoc]
    refine ih (fun j => x j.succ) fun l' sub mem => ?_
    have := h l' (List.Subset.trans (List.subset_cons_self ..) sub) (Fin.cases (sub List.mem_cons_self) mem)
    rw [show (fun j => F.hash (.inl (x j))) = Fin.cons (F.hash (.inl (x 0))) fun j => F.hash (.inl (x j.succ)) from
      (Fin.cons_self_tail fun j => F.hash (.inl (x j))).symm] at this
    exact this
theorem lockValues_eq (i : Party) (t : Task) (B : Fin 5 → LockMatrix) (ct : Fin 5 → Ciphertext) (π : LockPlace)
    (h : π.val < lockLength #t.signers) : lockValues (G.secrets i) t.signers B ct π =
    Two.Up.Tokens.ofLock (setup E Z C) (G.task t).set (G.store.share (G.task t)) B ct i ⟨π, h⟩ := by
  unfold Two.Up.Tokens.ofLock
  rw [Fin.ofNat_val_eq_self]; rfl

set_option maxRecDepth 20000 in
/-- One attempt of step R3. -/
theorem close_round {i : Party} {t : Task} {n : ℕ} {a : Attempt} {k : Kept E} {o : Pick} {W x ls l'} {A : Attempt → Prop}
    (hi : i ∉ C) (wave : G.Waved l i t (W.rid (links F Z C)) W) (seeds : hashed F Z C (W.seedsIn (links F Z C) x) ∈ l)
    (told : hashed F Z C (W.toldIn (links F Z C) x ls) ∈ l) (hl : ls a = some l') (ok : A a)
    (try' : w.mem.tries n a = .told (G.attempt i t n a k.block) W x o) (dith : G.Dithered w i t n a k true) :
    G.Sim (G.secrets i) (shareLock (G.secrets i) t.signers (W.rid (links F Z C))
      ((links F Z C).hash (W.toldIn (links F Z C) x ls)) a ((k, o), l')) (wide (.close n a ls)) l w fun y l₁ y' u =>
      G.Within w n (fun j => j = a ∧ A a) l₁ u ∧
        (some y.1 = y'.map fun v π => if π.val < lockLength #t.signers then topBits (v π) else 0) ∧
        u.mem.tries n a = .locked (G.attempt i t n a k.block) W x o ls ∧ G.Tokened u i t n a k y.2 := by
  obtain ⟨ctilde, c⟩ := o
  obtain ⟨⟨d₀, old₀, hy⟩, free⟩ := dith
  obtain ⟨B, reply, tries, signers, mu⟩ := W
  obtain ⟨L, coin, hB⟩ := wave.2.1.1
  obtain rfl : B = G.batch t L coin := hB
  set W : Wide.Tokens.Content (setup E Z C) := ⟨G.batch t L coin, reply, tries, signers, mu⟩ with hW
  let at' := G.attempt i t n a k.block
  let y := at'.onLock G.low.T W x (ctilde, c) ls l'
  rw [shareLock_eq]
  refine .hash fun _ => .hashEach _ fun l₀ sub₀ halves => .hash fun _ =>
    .left (x := Up.multOf G.low.top (W.rid (links F Z C), a) ctilde l')
    (gives_old fun _ _ => .each fun j => gives_oracle (.lockMatrix _ a ctilde (lockTag j l')) _ _) fun X Y _ e => ?_
  rw [val_wide, Low.val_close (a := at') try' hl fun u h1 h2 => free u h1 fun _ => h2, val_token hi]
  refine avg_le_avg fun tk _ => ?_
  rw [val_drawn hi]
  refine le_of_le_of_eq (avg_le_avg fun u _ => ?_) (avg_lock n a (length_le t.signers) _ ..)
  have p1 := gives_old (gives_pad (l := .inl (lockInput F i G.table a k.block c l') :: l₀)
    hi wave.1 .lock nofun ⟨(links F Z C).hash (W.toldIn (links F Z C) x ls), a,
      F.hash (.inl (lockInput F i G.table a k.block c l'))⟩ y rfl rfl)
  refine (p1 _ _ _).trans_le ?_
  refine (val_pure ..).trans_le ?_
  refine e _ _ _ _ ⟨⟨?_, rfl, ?_⟩, ?_, put_self .., ⟨d₀, ?_, hy⟩, ?_, ?_⟩
  · refine Near.mono (A := (· = a)) (Near.quiet rfl (fun m b v h => ?_) rfl) fun _ z => ⟨z, ok⟩
    exact (setAt_other _ _ h).trans (setAt_other _ _ h)
  · have sub₁ : l₀ ⊆ .inl (lockInput F i G.table a k.block c l') :: l₀ := List.subset_cons_self ..
    have sub := List.Subset.trans (List.Subset.trans (List.subset_cons_self ..) sub₀) sub₁
    intro z m
    rcases List.mem_cons.1 m with rfl | m
    · refine .inr ((wave.mono sub).fit rfl fun v m => ?_)
      simp only [Wide.Tokens.Input.hashed, Wide.Tokens.At.onLock, Wide.Tokens.Content.chain, Wide.Tokens.Input.batch, List.mem_cons,
        List.mem_append, List.mem_map, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨j, -, rfl⟩
      exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr (.inr (.inr (List.mem_cons_self ..))))),
        .inr (.inr (.inr (.inr (.inr (sub₁ (sub₀ (List.mem_cons_self ..))))))),
        .inr (.inr (.inr (.inr (.inr (sub told))))), .inr (.inr (.inr (.inl rfl))), .inr (.inr (.inr (.inr (.inl rfl)))),
        .inr (.inr (.inr (.inr (.inr (sub seeds))))), .inr (.inr (.inr (.inr (.inr (sub₁ (halves j))))))]
    · exact .inl m
  · refine congrArg some (funext fun π => ite_congr rfl (fun h => congrArg topBits ?_) fun _ => rfl)
    refine (add_assoc _ _ _).symm.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) rfl) rfl)
    refine Eq.trans ?_ (dif_pos h).symm
    exact congrArg (fun z => ((smudge E .lock (2 ^ 11) z (u π) : ℤ) : ZMod (2 ^ 11))) (lockValues_eq i t _ _ π h)
  · exact (setAt_ne _ (by simp) _).trans ((setAt_ne _ (by simp) _).trans old₀)
  · exact (setAt_ne _ (by simp) _).trans (setAt_same ..)
  · exact (setAt_ne _ (by simp) _).trans ((setAt_ne _ (by simp) _).trans (free _ nofun fun _ => nofun))

theorem told_keeps (G : Ground F Z C) {s : State E} {r : ℕ} {t rid view live} (h : s.run r = .told t rid view live) (v) :
    G.Keeps s r (.values v) := by
  intro i g l w _ hi all mem _
  have h' : (s.bare G.offset).run r = .told t rid view fun a => (live a).map fun v => (v.1.shown, v.2) := congrArg Run.bare h
  rw [step_told h, thin_told g h']
  simp only [bare_alive, Option.isSome_map]
  split_ifs with al full
  · have tie := mem.runs r
    rw [h] at tie
    rcases tie with z | ⟨-, W, o, wave, rfl, seeds, tries⟩
    · obtain ⟨_, _, _, _, e⟩ := al; cases e.symm.trans z
    obtain rfl := wave.2.1.2.1
    rw [mem.secrets]
    set n := g.batch (W.rid (links F Z C)) with hn
    have holds (a) : (s.run r).Holds (W.rid (links F Z C)) a ↔ (live a).isSome := by rw [h]; exact and_iff_right rfl
    refine .hash fun _ => .right (own_hash _) (.bind (Sim.tries n ((s.run r).Holds (W.rid (links F Z C)))
      (fun a (x : Option (LockBits × Token #t.signers)) (y : Option LockShare) u =>
        (x.map (·.1) = y.map fun v π => if π.val < lockLength #t.signers then topBits (v π) else 0) ∧ ∀ k ∈ live a, ∃ z ∈ x,
          u.mem.tries n a = .locked (G.attempt i t n a k.1.block) W o k.2 v ∧ G.Tokened u i t n a k.1 z.2)
      (fun _ _ _ _ _ e q => ⟨q.1, fun k m => let ⟨z, b, c, d⟩ := q.2 k m; ⟨z, b, e.1.trans c, d.keep e⟩⟩)
      fun a l' u sub near => ?_) fun x l' y u ⟨sub, within, done⟩ => .pure ?_)
    · beta_reduce
      cases e : live a with
      | none => exact .pure ⟨.refl, rfl, nofun⟩
      | some k =>
        obtain ⟨l₀, e'⟩ := Option.isSome_iff_exists.1 ((full a).2 (by beta_reduce; rw [e]; rfl))
        have sub' : l ⊆ l' := List.Subset.trans (List.subset_cons_self ..) sub
        have same := (near.same a (not_not.2 rfl)).1
        rw [e']
        exact .mapLeft ((close_round (k := k.1) (o := k.2) hi (wave.mono sub') (sub' seeds) (sub (List.mem_cons_self ..)) e'
          ((holds a).2 (by rw [e]; rfl)) (same.1.trans (tries a k e).1) ((tries a k e).2.keep same)).mono
          fun _ _ _ _ q => ⟨q.1, q.2.1, fun _ m => by cases m; exact ⟨_, rfl, q.2.2⟩⟩)
    · have sub' := List.Subset.trans (List.subset_cons_self ..) sub
      have from' {a q} (m : ((live a).bind fun k => (x a).bind fun z => some (k, z.2)) = some q) :
          live a = some q.1 ∧ ∃ z, x a = some z ∧ z.2 = q.2 := by
        rcases e : live a with _ | k <;> rcases e' : x a with _ | z <;> rw [e, e'] at m <;> cases m
        exact ⟨rfl, z, rfl, rfl⟩
      have z := Post.turn (x := .values v) (out := .locks fun a => (x a).map (·.1)) (r := r)
        (X := .locked t (W.rid (links F Z C)) ((links F Z C).hash (W.toldIn (links F Z C) o v))
          fun a => (live a).bind fun k => (x a).bind fun z => some (k, z.2)) all mem al within sub' id
        (fun rid' a c => ⟨c.1, (holds a).2 (by obtain ⟨q, e⟩ := Option.isSome_iff_exists.1 c.2; rw [(from' e).1]; rfl)⟩)
        (.inr ⟨al, W, o, v, wave.mono sub', rfl, sub' seeds, sub (List.mem_cons_self ..), fun a q m => by
          obtain ⟨e, z, e', e''⟩ := from' m
          obtain ⟨z', b, c⟩ := (done a).2 _ e
          cases e'.symm.trans b
          exact e'' ▸ c⟩)
      refine ⟨congrArg _ (funext fun a => (done a).1.symm), Eq.trans (congrArg (fun k => (s.bare G.offset).put r
        (Run.locked t _ _ k)) (funext fun a => ?_)) z.bare, z.global, z.member, z.frame, z.next, z.logs⟩
      cases e : live a with
      | none => simp only [e]; rfl
      | some k => obtain ⟨z', b, -⟩ := (done a).2 _ e; simp only [e, show x a = some z' from b]; rfl
  · exact .pure (.drop' (A := fun _ => False) all mem al.live .refl (List.Subset.refl _))
  · exact .pure (.refuse all mem)
end Ground
end Graupel.Turns.Whole.Mirror
