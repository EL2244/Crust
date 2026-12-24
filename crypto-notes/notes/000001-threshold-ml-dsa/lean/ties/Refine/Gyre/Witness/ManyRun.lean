import Gyre.Party.Many.Witness.Arrives
import Gyre.Party.Many.Witness.Sign
import Refine.Gyre.Main
/-! # A run that makes a key, moves it and signs, in the game with many records played with the code -/
noncomputable section
namespace Refine.Gyre.Witness.OnCode
open Aeneas Aeneas.Std Classical Common gyre Rust Polynomial
open _root_.Gyre _root_.Gyre.Party.Many _root_.Gyre.Party.Many.Witness

variable (w : Cast) (X : Party.Table → Ext) (wide : Bool)
/-- The code as the machine of the game, with the outside calls for the table `g`. -/
abbrev machine (g : Party.Table) : Party.Many.Machine := @Many.code (X g) (Party.oracles w.κ g)
/-- A state of the game on the code, and the state of the game on the specification that it stands for. -/
abbrev St := State w.p (member.Member × Party.Member) task.Share
def seen (s : St w) : w.St := Many.shadow (·.2) share s
/-- The chance, in the game on the code, that the draws are those of the cast and that the last state meets `φ`. -/
def odds (𝒜 : Party.Many.Adversary w.p) (φ : St w → Prop) : ℝ := Env.closed.Pr do
  let g ← sample (unif Party.Table); let ids ← sample (unif (Fin w.p.N → Party.Seed)); let links ← sample (unif (Fin w.K → Party.Seed))
  let r ← (𝒜 (keys w.κ ids)).serve (answer w.κ w.K ids g (machine w X g) links wide) ⟨[], [], [], [], [], []⟩
  pure ((g, ids, links) = (w.g, w.ids, w.links) ∧ φ r.2)
/-- Under its link seed, member `j` of the second record holds a Rust share that stands for its point of `Q` under the new name. The translated call
`newcomer::receive` returned this share, on Rust values that hold the member's identity, number and link seed, and the task and bytes of a move in `l`. -/
def Took (l : List (Move w.p)) (old new : Party.Sharing) (Q : Fin 1280 → Fq[X]) (s : St w) (j : ℕ) : Prop :=
  ∃ e ∈ s.held (w.slot₂ j), e.party = w.a₂ j ∧ ShareIs e.held (w.taken wide old new Q j) ∧
    ∃ (c : Party.Committee) (o : Party.Sharing) (n : Unread) (me : task.Identity) (x : task.Task) (i : U32) (link fresh : Array U8 64#usize) (u : Slice U8)
      (held : _) (receipt : _), .receive (w.a₂ j) c o (w.c₂ old) (bytes u.val) n ∈ l ∧ identity me [] = w.you j ∧
      TaskIs x ((Job.reshare o.name (w.c₂ old) n).task c wide (some o)) ∧ i.val = j ∧ bytes link.val = w.link₂ j ∧
      @newcomer.receive (X w.g) me x i link held u fresh = .ok (.Ok (e.held, receipt))
/-- Each Rust member stands to the member of the specification beside it in a relation that all calls keep, as in `Members`, so both have given the same replies.
Each Rust share on a disk is well formed. -/
def Tied (s : St w) : Prop :=
  (∃ R, @Simulates (X w.g) w.O R ∧ ∀ x ∈ s.procs, R true x.member.1 x.member.2) ∧ ∀ e ∈ s.disk, ShareIs e.held (share e.held)

variable {w X wide} {k : Circuit.KeyDraw} {old new : Party.Sharing} {P Q : Fin 1280 → Fq[X]} {M b : Bytes} {σ : Sig} {l : List (Move w.p)} {ap : ℕ → Bytes × Bytes}
/-- Each state that the moves reach on the specification is the image of a state that they reach on the code. -/
theorem lift (hW : Words64) (hs : Stock w.κ) (hA : Answers (X := X w.g) w.O) (hd : w.dec = Many.decoder) {s} (h : Reach w wide H E Ends l s) :
    ∃ s' : St w, Arrives w.κ w.ids w.g (machine w X w.g) w.links wide l s' ∧ seen w s' = s ∧ Tied w X s' := by
  have S : Many.Mirrors w.p (machine w X w.g) (Party.Many.machine w.O H E Ends w.dec) (·.2) share
      (fun L me x => Inv w.O true x.1 x.2 ∧ Party.Owns L x.2 ∧ x.2.Lists me) (fun L h => ShareIs h (share h) ∧ (share h).link = L) Many.Held := hd ▸ @Many.mirrors (X w.g) _ w.p hW hA
  suffices ∃ s' : St w, Arrives w.κ w.ids w.g (machine w X w.g) w.links wide l s' ∧ seen w s' = s ∧
      Many.Kept (Many.seedAt w.links) (Party.Many.identity w.κ w.ids · []) (fun L me x => Inv w.O true x.1 x.2 ∧ Party.Owns L x.2 ∧ x.2.Lists me) (fun L h => ShareIs h (share h) ∧ (share h).link = L) s' from
    this.imp fun _ z => ⟨z.1, z.2.1, ⟨_, @simulates (X w.g) _ hW hA, fun x hx => (z.2.2.1 x hx).1⟩, fun e he => (z.2.2.2 e he).1⟩
  induction h with
  | start => exact ⟨⟨[], [], [], [], [], []⟩, .start, rfl, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | move x y _ _ hy ih =>
    obtain ⟨s', a, rfl, kept⟩ := ih
    obtain ⟨e, keeps⟩ := Many.answer_onto w.κ w.K w.ids w.g S (fun j v => held_identity (Party.Many.identity w.κ w.ids j v) (hs.short _).1 (hs.short _).2
      (by simp [Party.Many.identity])) w.links wide x s' kept
    replace e : Env.closed.law (w.answer wide H E Ends x (seen w s')) = _ := (congrArg Env.closed.law e).trans (Env.law_map ..)
    obtain ⟨y', hy', rfl⟩ := (PMF.mem_support_map_iff ..).1 (e ▸ hy)
    exact ⟨y'.2, .move x y' a hy', rfl, Party.Witness.leaves_closed keeps hy'⟩
theorem pick_holds {α : Type} {P : α → Prop} {a} (h : pick P = some a) : P a := by
  unfold pick at h; split_ifs at h with e; exact Option.some.inj h ▸ e.choose_spec
theorem got_holds {α : Type} {r : Result α} {a} (h : got r = some a) : r = .ok a := by
  unfold got at h; split_ifs at h with e; exact Option.some.inj h ▸ e.choose_spec
theorem took {s : St w} (h : Arrives w.κ w.ids w.g (machine w X w.g) w.links wide l s) (is : ∀ e ∈ s.disk, ShareIs e.held (share e.held))
    (z : Party.Many.Witness.Signed w wide H E Ends assemble l (seen w s) k old new P Q ap M σ b) {j} (hj : j ∈ w.here₂) : Took w X wide l old new Q s j := by
  have held := z.held j hj
  rw [seen, Many.shadow_held, Option.map_map] at held
  obtain ⟨e, he, eq⟩ := Option.map_eq_some_iff.1 held
  replace eq : share e.held = w.taken wide old new Q j := eq
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 he
  have mem : y.1 ∈ s.disk := List.fst_mem_of_mem_zipIdx (List.mem_of_find?_eq_some hy)
  have slot : y.1.slot = w.slot₂ j := have := List.find?_some hy; (of_decide_eq_true this).1
  obtain ⟨l₀, s₀, -, -, car, disk, -⟩ := z.moved
  have ne := car.key.2.2.2.2
  obtain ⟨i, -, nw⟩ := (car.only (Many.entry share y.1) (disk ▸ List.mem_map_of_mem mem)).resolve_left fun ⟨i, _, x⟩ =>
    ne ((congrArg (·.sharing.name) eq).symm.trans (congrArg (·.held.sharing.name) x))
  obtain rfl : i = j := nw.2.2.2.2.1.symm.trans (congrArg (·.party) eq)
  obtain ⟨v, c, o, n, held, u, r, move, rc⟩ := (h.came _ mem).resolve_left fun x =>
    ne ((congrArg (·.sharing.name) eq).symm.trans (x.symm.trans nw.2.2.2.2.2.2.2.1))
  have party : y.1.party = w.a₂ i := nw.1
  have record : y.1.record = w.c₂ old := nw.2.2.2.2.2.2.1
  rw [party, record] at move
  rw [party, record, slot, (car.second.honest i hj).2.1] at rc
  refine ⟨_, he, party, eq ▸ is _ mem, ?_⟩
  simp only [machine, Many.code, Option.bind_eq_bind, Option.pure_def] at rc
  generalize ea : pick _ = a at rc
  rcases a with _ | a; · cases rc
  obtain ⟨a1, a2, a3, a4, a5⟩ := pick_holds ea
  rw [Option.bind_some] at rc
  generalize er : Refine.Gyre.got _ = r' at rc
  rcases r' with _ | ⟨x, t⟩ | _ <;> cases rc
  exact ⟨c, o, n, a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.2, a.2.2.2.2.1, heldAs held, t, a5.symm ▸ move,
    congrArg (fun y : Party.Identity => { y with fresh := [] }) a1, a2, a3, a4, got_holds er⟩
theorem pk_bytes (rho : Rho) (A A' : Mat) (t : Vec 6 Fq) : (Fips204.pkOf false ((rho, A), t)).1 = (PK.of (rho, A') t).encode := by
  have trip := Fips204.pk_trip (p := Fips204.ml65) (List.ofFn rho) (Fips204.ofVec fun i => ((high t i).val : ℤ)) List.length_ofFn fun i j => by
    simp only [Fips204.ofVec, Fin.getElem_fin, Vector.getElem_ofFn]
    have := (high t (finProdFinEquiv (i, j))).isLt
    constructor <;> omega
  have enc := Fips204.encode_toPK trip.1 default
  show Fips204.pkEncode Fips204.ml65 _ _ = _
  rw [← enc]
  generalize e : Fips204.pkEncode Fips204.ml65 (List.ofFn rho) (Fips204.ofVec fun i => ((high t i).val : ℤ)) = pk at trip
  have hr : (fun i : Fin 32 => pk.getD i 0) = rho := funext fun i => by
    rw [← e, Fips204.pkEncode, List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact i.isLt),
      List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]
  simp only [Fips204.toPK, PK.of, PK.encode_form, hr, trip.2, Fips204.Derived.toVec_ofVec, Int.toNat_natCast]
  congr 2; funext i; exact Nat.mod_eq_of_lt (high _ i).isLt
/-- The share that the game finds under a name on the code stands for the one that it finds on the specification. -/
theorem found {s : St w} {nm e} (h : (seen w s).disk.find? (·.held.sharing.name = nm) = some e) :
    ∃ e', s.disk.find? (fun x => (sharing x.held.sharing).name = nm) = some e' ∧ Many.entry share e' = e :=
  Option.map_eq_some_iff.1 ((Many.shadow_find (ψ := share) (sh := fun h => sharing h.sharing) (sh' := (·.sharing)) (·.2) s (fun _ => rfl)
    (·.name = nm)).symm.trans h)
theorem opened_seen (s : St w) : (seen w s).opened logOf = s.opened (logOf ·.2) := by
  simp only [State.opened, seen, Many.shadow, List.flatMap_map, Many.proc]
theorem broken_seen (s : St w) (r : Bytes) : (seen w s).Broken logOf r = s.Broken (logOf ·.2) r := by
  simp only [seen, Many.shadow, State.Broken, List.getElem?_map, Option.mem_def, Option.map_eq_some_iff, exists_exists_and_eq_and, Many.proc]
variable {s : St w} {NG N : ℕ} {e : Party.Many.Entry w.p Party.Share}
theorem odds_pos (led : Arrives w.κ w.ids w.g (machine w X w.g) w.links wide l s) {out φ} (h : φ s) : 0 < odds w X wide (script l out) φ :=
  led.pos (M := machine w X) out (k := fun g ids links r => pure ((g, ids, links) = (w.g, w.ids, w.links) ∧ φ r.2)) (Party.Witness.mem_pure _) ⟨rfl, h⟩
theorem lax_pos (led : Arrives w.κ w.ids w.g (machine w X w.g) w.links wide l s) {nm} (lax : Lax w H E NG N (nm, M, σ) (seen w s) e) :
    0 < laxGame w.p w.κ w.K (machine w X) wide H E NG N (script l (nm, M, σ)) := by
  obtain ⟨e, fd, rfl⟩ := found lax.1
  obtain ⟨V, acc⟩ := Party.Seeds.accepts_pure H (.of ((sharing e.held.sharing).rho, E (sharing e.held.sharing).rho) (sharing e.held.sharing).t) M σ
  unfold laxGame
  refine led.pos (M := machine w X) _ (P := V ∧ e.fit ∧ ¬ s.Broken (logOf ·.2) e.root ∧ (s.born (logOf ·.2)).length ≤ NG ∧
    ((s.opened (logOf ·.2)).map (·.2.2.2)).sum ≤ N) ?_ ⟨Party.Seeds.pure_true.1 (acc ▸ lax.2.1), lax.2.2.1, broken_seen s _ ▸ lax.2.2.2.1,
      by simpa only [State.born, opened_seen] using lax.2.2.2.2⟩
  dsimp only
  erw [fd]
  dsimp only
  erw [acc]
  exact Party.Witness.mem_pure _
/-- A win on the specification at the decoder of the code is a win on the code. -/
theorem game_pos (hW : Words64) (hs : Stock w.κ) (hA : ∀ g, Answers (X := X g) (Party.oracles w.κ g)) (hd : w.dec = Many.decoder) {s out}
    (r : Reach w wide H E Ends l s) (won : Won w H E Ends NG N out s e) : 0 < game w.p w.κ w.K (machine w X) wide H E NG N (script l out) := by
  rw [Main.manyPlayed hW w.p w.κ w.K X wide NG N _ hs hA, ← hd]
  exact r.game_pos won
theorem bytes_pos (led : Arrives w.κ w.ids w.g (machine w X w.g) w.links wide l s)
    (z : Party.Many.Witness.Signed w wide H E Ends assemble l (seen w s) k old new P Q ap M σ b) (won : Won w H E Ends NG N (new.name, M, σ) (seen w s) e)
    (hv : Fips204.verifyInternal Fips204.ml65 Fips204.real Mldsa.used (PK.of (new.rho, E new.rho) new.t).encode M b = some true) :
    0 < Party.Many.onBytes w.p w.κ w.K (machine w X) wide Fips204.real Mldsa.used NG N fun _ => plays l (.ret (new.name, M, b)) := by
  obtain ⟨e, fd, rfl⟩ := found won.1
  obtain ⟨l₀, s₀, -, -, car, disk, -⟩ := z.moved
  obtain ⟨i, -, nw⟩ := (car.only (Many.entry share e) (disk ▸ List.mem_of_find?_eq_some won.1)).resolve_left fun ⟨i, _, x⟩ =>
    have := List.find?_some fd; car.key.2.2.2.2 ((of_decide_eq_true this).symm.trans (congrArg (·.held.sharing.name) x))
  have key : (machine w X w.g).sharing e.held = new := nw.2.2.1
  unfold Party.Many.onBytes
  refine led.pos (M := machine w X) _ (P := _ ∧ s.Open w.κ w.ids w.O (fun h => sharing h.sharing) (logOf ·.2) NG N e M) ?_
    ⟨(pk_bytes new.rho (Fips204.matrixOf Fips204.real.G Mldsa.used new.rho) (E new.rho) new.t).symm ▸ hv,
      Many.shadow_open (·.2) s (ψ := share) (sh' := (·.sharing)) (log' := logOf) (fun _ => rfl) (fun _ => rfl) .. ▸ won.2.2⟩
  dsimp only
  erw [fd]
  dsimp only
  rw [key]
  exact Party.Witness.mem_pure _
end Refine.Gyre.Witness.OnCode
