import Graupel.Moves.Witness.Move
/-! # The first three rounds of a move, with the capsules that the greetings carry -/
noncomputable section
namespace Graupel.Reshare.Moves.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure)
open Graupel.Reshare.Control hiding Scene Plays Plays.bind Plays.map Does Conf Player round moving order Ended Moved Won Met started_add corrupt_add answer_step
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {β : Type} {g : (z : Query kem.CT) → z.Ans}
variable {y : Given L kem} {C D : Finset (Seat L)} {n : ℕ} {cmd : Orders L kem} {w : Conf F} {z : Taken E L kem} {old : L.Place} {name : Digest} {l : Leg L}
/-- Rounds 1 and 2 with the capsules, and then k. -/
theorem linking_caps {run} (st : Stand y C D n cmd w z) (small : n ≤ 2 ^ 21)
    (h : (Scene.mk y ⟨old, name, l.signers, l.new⟩ (now z w) 0 run : Scene (under F g)).Ready)
    (out : ∀ b, In ⟨old, name, l.signers, l.new⟩ b → (Request.mk old name l.signers l.new).seat b ∉ C) (free : ∀ i c, ¬ cmd i run c)
    {k : _ → _ → Player F β} {P} : let q : Request L := ⟨old, name, l.signers, l.new⟩
    let go (n : Fin 7) (P : Number → Prop) (x : Number → Input' L kem) (z : Taken E L kem) :=
      takes F (l.falls n).toList z >>= round F y.2 q run x (univ.filter P).toList
    (∀ r r' w' u, let s : Scene (under F g) := ⟨y, q, now z w, u, run⟩
      Stand y C (D ∪ l.falls 0 ∪ l.falls 1) (n + 512) (fun i n c => cmd i n c ∨ i ∉ D ∧ n = run ∧ c = asked y.1.pk q) w' r'.2 →
      Grows w w' → (fun b => nonceIn (r.1 b)) = marked (In q) s.nonce →
      (∀ b, In q b → (fun c => capsulesIn (r.1 c) b) = marked (q.Keyed b) fun c => (s.sent c b).1) → Linking g s (D ∪ l.falls 0 ∪ l.falls 1) w' r' →
      Plays g (k r r') w' P) →
    Plays g (go 0 (fun k => q.Old k ∨ q.New k) (fun _ => order y.1.pk q) z >>= fun r =>
      go 1 (fun k => q.Old k ∨ q.New k) (fun me => .inr (.inr (.greetings (fun k => nonceIn (r.1 k)) fun k => capsulesIn (r.1 k) me))) r.2 >>=
        k r) w P := by
  intro q _ next
  have inj : Injective q.seat := seat_inj h.admits.2.2.ne
  refine Plays.bind (plays_go (cmd' := fun i n c => cmd i n c ∨ i ∉ D ∧ n = run ∧ c = asked y.1.pk q) inj _ st (by omega) out
    (fun _ _ _ => free _) (fun _ _ _ => .inl) (fun _ _ _ e o => .inr ⟨fun m => o (mem_union_left _ m), rfl, (Sum.inl.inj e).symm⟩)
    (does_start h)) ?_
  rintro ⟨⟨y₁, z₁⟩, w₁⟩ ⟨st, r₁⟩
  choose! o said u e₁ using fun b m => (r₁.yes b m).imp fun o v => And.intro v.1 v.2.1
  have began (b) (n : In q b) (d : q.seat b ∉ D ∪ l.falls 0) : w₁.log.Started (q.seat b) run (asked y.1.pk q) :=
    (r₁.yes b n).elim fun _ v => ⟨_, _, (v.2.2 d).1⟩
  let s : Scene (under F g) := ⟨y, q, now z w, u, run⟩
  replace h : s.Ready := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10⟩
  have y₁' (b) (n : In s.q b) : y₁ b = some (.inr (.greeting (s.nonce b) (marked (s.q.Keyed b) fun c => (s.sent b c).1))) :=
    (said b n).trans (congrArg some (e₁ b n).1)
  have nonces : (fun b => nonceIn (y₁ b)) = marked (In s.q) s.nonce := funext fun b => by
    by_cases n : In s.q b
    · rw [y₁' b n, marked_pos n]; rfl
    · rw [show y₁ b = none from r₁.no b n, marked_neg n]; rfl
  have caps (b) (n : In s.q b) : (fun c => capsulesIn (y₁ c) b) = marked (s.q.Keyed b) fun c => (s.sent c b).1 := funext fun c => by
    by_cases v : In s.q c
    · rw [y₁' c v]
      show marked (s.q.Keyed c) (fun b => (s.sent c b).1) b = _
      by_cases x : s.q.Keyed b c
      · rw [marked_pos (keyed_symm n x), marked_pos x]
      · rw [marked_neg (mt (keyed_symm v) x), marked_neg x]
    · rw [show y₁ c = none from r₁.no c v, marked_neg fun x : s.q.Keyed b c => v (x.2.symm.imp_left (·.1))]; rfl
  dsimp only at st ⊢
  -- round 2
  refine Plays.bind (plays_go (Q := fun b z => z.1 = .inr (.tags (s.tags b s.q.Old .joined s.rid fun _ => b)) ∧
      s.At z.2 b (.joined (s.role b) s.rid) (s.Linked b)) inj _ st (by omega) out (fun _ _ e => by cases e) (fun _ _ _ => id)
      (fun _ _ _ e => by cases e) fun b n => by
    rw [caps b n, nonces]
    exact does_msg (s := s) (e₁ b n).2 fun ρ l => Sure.mono (acts_join (put_run ..) on_marked (marked_pos n) l.2)
      fun z ⟨e, l', d⟩ => have k : s.Linked b z.2 := ⟨⟨l'.1.trans l.1.1, l'.2.1.trans l.1.2.1, l'.2.2.trans l.1.2.2⟩,
          fun c v => (d c v).trans (by rw [l.1.1]; rfl)⟩
        ⟨by rw [e, ← k.tags]; rfl, z.2, by rw [e, put_put]; rfl, k⟩) ?_
  rintro ⟨⟨y₂, z₂⟩, w₂⟩ ⟨st, r₂⟩
  have yes := r₂.yes
  dsimp only at st yes ⊢
  have y₂' (b) (n : In s.q b) := said_of (yes b n)
  refine next _ _ _ u st (r₁.grows.trans r₂.grows) nonces caps ⟨fun b n d => ?_, fun b n => ⟨(y₂' b n).1, (y₂' b n).2.1⟩, r₂.no,
    fun i n => (r₂.same i n).trans (r₁.same i n)⟩
  obtain ⟨_, _, e⟩ := began b n fun m => d (mem_union_left _ m)
  have t := (y₂' b n).2.2 d
  obtain ⟨ρ, e', -⟩ := (e₁ b n).2
  exact ⟨⟨_, _, r₂.grows.1 e⟩, ⟨_, _, nonces ▸ t.1⟩, _, t.2, (congrArg (·.1.runs s.run) e').trans (put_run ..)⟩
/-- Rounds 1 to 3 with the capsules, and then k. -/
theorem rounds_caps {run} (st : Stand y C D n cmd w z) (small : n ≤ 2 ^ 21)
    (h : (Scene.mk y ⟨old, name, l.signers, l.new⟩ (now z w) 0 run : Scene (under F g)).Ready)
    (out : ∀ b, In ⟨old, name, l.signers, l.new⟩ b → (Request.mk old name l.signers l.new).seat b ∉ C) (free : ∀ i c, ¬ cmd i run c)
    {k : _ → _ → Player F β} {P} : let q : Request L := ⟨old, name, l.signers, l.new⟩
    let go (n : Fin 7) (P : Number → Prop) (x : Number → Input' L kem) (z : Taken E L kem) :=
      takes F (l.falls n).toList z >>= round F y.2 q run x (univ.filter P).toList
    (∀ r r' w' u, let s : Scene (under F g) := ⟨y, q, now z w, u, run⟩
      Stand y C (D ∪ l.falls 0 ∪ l.falls 1 ∪ l.falls 2) (n + 768) (fun i n c => cmd i n c ∨ i ∉ D ∧ n = run ∧ c = asked y.1.pk q) w' r'.2 →
      Grows w w' → (fun b => nonceIn (r.1 b)) = marked (In q) s.nonce →
      (∀ b, In q b → (fun c => capsulesIn (r.1 c) b) = marked (q.Keyed b) fun c => (s.sent c b).1) → Begun g s (D ∪ l.falls 0 ∪ l.falls 1 ∪ l.falls 2) w' r' →
      Plays g (k r r') w' P) →
    Plays g (go 0 (fun k => q.Old k ∨ q.New k) (fun _ => order y.1.pk q) z >>= fun r =>
      go 1 (fun k => q.Old k ∨ q.New k) (fun me => .inr (.inr (.greetings (fun k => nonceIn (r.1 k)) fun k => capsulesIn (r.1 k) me))) r.2 >>=
        fun r' => go 2 q.Old (fun me => .inr (.inr (.tags fun k => tagsIn (r'.1 k) me))) r'.2 >>= k r) w P := by
  intro q _ next
  have inj : Injective q.seat := seat_inj h.admits.2.2.ne
  refine linking_caps st small h out free ?_
  rintro r₁ ⟨y₂, z₂⟩ w₂ u s st grow nonces caps r₂
  replace h : s.Ready := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10⟩
  have y₂' := r₂.yes
  dsimp only at st y₂' ⊢
  refine Plays.bind (plays_go (Q := fun b z => z.1 = .inr (.points (fun i => if i ∈ low (L.t l.new) then none else
      (marked (·.val < L.n l.new) (s.stream b.party) i).map (s.dealt b.party (point i) + ·)) (s.tags b s.q.New .dealt s.rid fun _ => b)) ∧
      s.At z.2 b .idle (s.Linked b)) inj _ st (by omega) (fun b n => out b (.inl n)) (fun _ _ e => by cases e) (fun _ _ _ => id)
      (fun _ _ _ e => by cases e) fun b n => by
    rw [Scene.passed h (.inl n) n (fun _ => id) (fun c v => congrArg tagsIn (y₂' c v).1) r₂.no]
    refine does_gets (y₂' b (.inl n)).2 fun ρ k => ?_
    have := acts_deal (F := under F g) (g := oraOf g) (ek := y.2) (i := b.party) (ρ := ρ) (put_run (s.core b) s.run (.joined (s.role b) s.rid)) n.1
    rw [k.tags, k.tags] at this
    have str : marked (·.val < L.n l.new) (fun j => streamAt (under F g) ρ s.run b (newNo j) s.rid (j ∉ low (L.t l.new))) =
        marked (·.val < L.n l.new) (s.stream b.party) := funext fun j => by
      unfold marked
      split_ifs with v
      · beta_reduce
        rw [streamAt, k.2 _ ⟨fun e : newNo j = b => (new_high j).not_gt (e ▸ n.1), .inl (new_iff.2 v)⟩, Scene.stream, old_party n.1]
      · rfl
    have own : ((s.core b).put s.run (.joined (s.role b) s.rid)).held.elim 0 (·.secrets.share) = s.share b.party :=
      congrArg (fun i => shareOf (s.m i).1) (Prod.ext (if_pos n.1) rfl)
    have coin : (under F g).prf (coinAt ρ b.party b) (.draw b (u b) .blinds s.rid) = s.blinds b.party := by
      rw [k.1.coin, Scene.blinds, old_party n.1]
    dsimp only at this
    rw [own] at this
    unfold Scene.dealt
    exact coin ▸ str ▸ this) ?_
  rintro ⟨⟨y₃, z₃⟩, w₃⟩ ⟨st, r₃⟩
  have yes := r₃.yes
  dsimp only at st yes ⊢
  have y₃' (b) (n : s.q.Old b) := said_of (yes b n)
  refine next _ _ _ u st (grow.trans r₃.grows) nonces caps ⟨fun b n d => ?_, fun b n => ⟨(y₃' b n).1, (y₃' b n).2.1,
    fun d => ⟨_, _, _, ((y₃' b n).2.2 d).1⟩⟩, r₃.no, fun b n => r₃.same _ (fun _ o e => n.1.not_gt (inj (a₁ := b) e ▸ o.1)) ▸ (y₂' b (.inr n)).2,
    fun i n => (r₃.same i fun b m => n b (.inl m)).trans (r₂.rest i n)⟩
  obtain ⟨⟨_, _, a⟩, ⟨_, _, a'⟩, m, i, e⟩ := r₂.began b n fun m => d (mem_union_left _ m)
  exact ⟨⟨_, _, r₃.grows.1 a⟩, ⟨_, _, r₃.grows.1 a'⟩, m, r₃.grows.2 _ i, e⟩
end Graupel.Reshare.Moves.Control
