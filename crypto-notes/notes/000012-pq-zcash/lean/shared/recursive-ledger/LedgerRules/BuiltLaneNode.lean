import LedgerRules.ProfileQuorumAuthority
import LedgerRules.ProfileWordEvents
import LedgerRules.SafePaid
import LedgerRules.LaneCallLimit
import LedgerRules.LaneRowChains
import LedgerRules.LaneEntryBirth
/-! The node with the built lane: Fresh, funding and the screen's section are discharged; the lane hashes with SHA-256. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam LedgerRules.ChainCircuits.TransparentLane _root_.Lane
section
variable {E : Type} {Q : _root_.Lane.Par Nat E}
def Sm (l : List (Cl Nat)) : Prop := ∀ a ∈ l, a.1 < 40
theorem Sm_nil : Sm [] := nofun
theorem Sm_pair {t xs l} (h : Sm l) (k : t < 40 := by decide) : Sm ((t, xs) :: l) := forall_mem_cons.2 ⟨k, h⟩
theorem Sm_app {l m} (a : Sm l) (b : Sm m) : Sm (l ++ m) := forall_mem_append.2 ⟨a, b⟩
theorem Sm_flat {α} {l : List α} {f} (h : ∀ a, Sm (f a)) : Sm (l.flatMap f) := fun x m => let ⟨a, _, q⟩ := mem_flatMap.1 m; h a x q
theorem Sm_map {α t} {l : List α} {f : α → List Nat} (k : t < 40 := by decide) : Sm (l.map fun a => (t, f a)) := forall_mem_map.2 fun _ _ => k
theorem sm_climb {t x p} (k : t < 40 := by decide) : Sm (cClimb Q t x p) := by
  induction p with
  | nil => exact Sm_nil
  | cons _ _ ih => exact Sm_app ih (Sm_flat fun _ => Sm_pair Sm_nil k)
theorem sm_ids {mu j l} : Sm (cIds Q mu j l) := by
  induction l generalizing j with
  | nil => exact Sm_nil
  | cons _ _ ih => exact Sm_pair ih
macro "sm" : tactic => `(tactic| repeat' first
  | exact Sm_nil | exact Sm_map | exact sm_climb | exact sm_ids | refine Sm_pair ?_ | refine Sm_flat fun _ => ?_ | refine Sm_app ?_ ?_)
theorem sm_mu {e} : Sm (cMu Q e) := by unfold cMu ask th; sm
theorem sm_item {y i} : Sm (cItem Q y i) := Sm_app sm_mu (Sm_flat fun _ => sm_ids)
theorem sm_spend {mu l U} : Sm (cSpend Q mu l U) := by
  induction l generalizing U with
  | nil => exact Sm_nil
  | cons _ _ ih => exact Sm_flat fun _ => Sm_app (by unfold cKey ask th; refine Sm_app ?_ ?_ <;> sm) ih
theorem sm_ready {f s l} : Sm (cReady Q f s l) := by
  induction f generalizing s l with
  | zero => exact Sm_nil
  | succ _ ih => exact Sm_flat fun _ => Sm_app (Sm_flat fun _ => sm_spend) (Sm_flat fun _ => ih)
variable {o : Ops W4} {c : Cf W4 E}
theorem sm_sec (x) : Sm (cSec c x) := Sm_app (Sm_pair (Sm_app sm_mu (Sm_flat fun _ => Sm_pair Sm_nil))) sm_item
theorem sm_tr {d l} : Sm (cTr c d l) := by
  induction d generalizing l with
  | zero => match l with | [] | [_] => exact Sm_pair Sm_nil | _ :: _ :: _ => exact Sm_nil
  | succ k ih => match l with
    | [] | [_] => exact Sm_pair Sm_nil
    | _ :: _ :: _ => exact Sm_app ih (Sm_app ih (Sm_flat fun _ => Sm_flat fun _ => Sm_pair Sm_nil))
theorem sm_lane {ch} : Sm (TransparentLane.laneC o c ch) := by
  induction ch with
  | nil => exact Sm_nil
  | cons _ _ ih => exact Sm_app (Sm_flat fun _ => Sm_app (Sm_flat sm_sec) (Sm_app Sm_map (Sm_app (Sm_flat fun _ => sm_item)
      (Sm_app sm_ready (Sm_flat fun _ => Sm_app sm_item (Sm_flat fun _ => Sm_app sm_tr (Sm_app sm_tr (by unfold th; sm)))))))) ih
/-- an id fixes its address -/
theorem fil_one (N : NoCol Q) {e e'} (a : Fil Q e) (b : Fil Q e') (i : e.id = e'.id) : e.w = e'.w := by
  obtain ⟨_, _, _, a1, a2, a3⟩ := a; obtain ⟨_, _, _, b1, b2, b3⟩ := b
  have := (N.h a1 (i ▸ b1)).2
  simp only [cons.injEq, and_true] at this
  cases this.1; cases N.num this.2; cases mu_inj N a2 b2
  exact congrArg Out.w (Option.some.inj (a3.symm.trans b3))
/-- the surplus shown covers what the miner takes -/
theorem surplus_ge {P h a t} (u : (TransparentLane.reads c).surplus o P h (some a) = some t) : (a.2.2.vin : Int) + toInt h.vbal - vO a.2.2.outs ≤ t := by
  have e := Option.some.inj (Option.ite_none_right_eq_some.1 u).2
  have := worth_le (c := c) (l := itemMints c.P a.1 (TransparentLane.item c a (h.m o P) (toInt h.vbal))) (r := a.2.2.outs) (by
    rw [show a.2.2.outs = (TransparentLane.item c a (h.m o P) (toInt h.vbal)).outs by unfold TransparentLane.item; split <;> simp [Item.outs, Sec.tx]]
    unfold itemMints; cases hMu c.P _; exact nil_sublist _; simpa using mints_sub ..)
  simp only [TransparentLane.reads] at e; omega
/-- the bytes hashed, and SHA-256 read as a word -/
def shaIn (net : Nat) (a : Call W4) : Bytes := Codec.toLE 32 a.1 ++ Codec.toLE 32 net ++ a.2.flatMap (·.bytes)
def shaW (m : Bytes) : W4 := .ofNat (Codec.ofLE (sha256 m))
theorem sha_eq (net) (a : Call W4) : shaH net a.1 a.2 = shaW (shaIn net a) := by unfold shaH shaW shaIn; with_reducible rfl
theorem bytes_inj {u v : List W4} (h : u.flatMap (·.bytes) = v.flatMap (·.bytes)) : u = v := by
  have k : ∀ x : U, Codec.ofLE ((range 8).map fun i => (x >>> UInt64.ofNat (8 * i)).toUInt8) = x.toNat := fun x => by
    have := x.toNat_lt
    simp [range_succ, Codec.ofLE, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; omega
  have g : ∀ {x y : U} {r s}, (range 8).map (fun i => (x >>> UInt64.ofNat (8 * i)).toUInt8) ++ r =
      (range 8).map (fun i => (y >>> UInt64.ofNat (8 * i)).toUInt8) ++ s → x = y ∧ r = s := fun e =>
    (append_inj e (by simp)).imp_left fun e => UInt64.toNat_inj.1 (by rw [← k, e, k])
  induction u generalizing v with
  | nil => cases v; rfl; cases h
  | cons x u ih => cases v with
    | nil => cases h
    | cons y v =>
      simp only [flatMap_cons, W4.bytes, flatMap_nil, append_nil, append_assoc] at h
      obtain ⟨a, h⟩ := g h; obtain ⟨b, h⟩ := g h; obtain ⟨d, h⟩ := g h; obtain ⟨e, h⟩ := g h
      rw [ih h]; cases x; cases y; cases a; cases b; cases d; cases e; rfl
theorem shaIn_inj {net a b} (x : a.1 < 256) (y : b.1 < 256) (e : shaIn net a = shaIn net b) : a = b := by
  obtain ⟨u, v⟩ := append_inj e (by simp [Codec.length_toLE])
  have := congrArg Codec.ofLE (append_inj u (by simp [Codec.length_toLE])).1
  rw [Codec.ofLE_toLE _ _ (by omega), Codec.ofLE_toLE _ _ (by omega)] at this
  exact Prod.ext this (bytes_inj v)
/-- the built lane on bytes: all checks on, hash H -/
structure LaneTies (c : Cf W4 E) (H : Nat → List W4 → W4) : Prop where
  on : c.off = 0
  h : c.P.h = hB H fun _ => true
  num : c.P.num = id ∧ c.dn = W4.ofNat
  up : c.up = W4.toNat
/-- one effect: value in, expiry, memo, input ids, outputs -/
def Same : Option (Nat × Bool × Sec E) → Option (Nat × Bool × Sec E) → Prop
  | none, none => True
  | some (_, _, a), some (_, _, b) => a.vin = b.vin ∧ a.exp = b.exp ∧ a.memo = b.memo ∧ a.ins.map (·.id) = b.ins.map (·.id) ∧ a.outs = b.outs
  | _, _ => False
variable {H} (g : LaneTies c H) {B : List (Cl Nat)} (nc : NC H (zero o) (B.map toW))
include g
theorem lim_val {t l w} (a : (c.lim B).P.h t l = some w) : toW (t, l) ∈ B.map toW ∧ hB H ((B.map toW).contains ·) t l = some w ∧
    w = (H (216 + t) (l.map .ofNat)).toNat := by
  obtain ⟨m, a⟩ := Option.ite_none_right_eq_some.1 a
  have : (B.map toW).contains (216 + t, l.map W4.ofNat) = true := contains_iff_mem.2 (mem_map_of_mem (f := toW) m)
  rw [g.h] at a
  exact ⟨mem_map_of_mem m, by simp only [hB, this] at a ⊢; exact a, (Option.some.inj (Option.ite_none_right_eq_some.1 a).2).symm⟩
include nc
theorem lim_nc : NoCol (c.lim B).P :=
  have N := noCol_of (P := { c.P with h := hB H ((B.map toW).contains ·) }) rfl g.num.1 nc.inj
  ⟨fun a b => N.h (lim_val g a).2.1 (lim_val g b).2.1, N.num⟩
theorem tied_same {Sg y m v x x'} (t : Tied o (reads (c.lim B)) Sg y m v x x') (d : ∀ a, a ∈ x ∨ a ∈ x' → (a.2.2.dig (c.lim B)).isSome) : Same x x' := by
  have k : ∀ a, a ∈ x ∨ a ∈ x' → (reads (c.lim B)).dig a ≠ zero o ∧ a.2.2.dig (c.lim B) = some ((reads (c.lim B)).dig a).toNat := fun a m => by
    obtain ⟨w, e⟩ := Option.isSome_iff_exists.1 (d a m)
    obtain ⟨u, _, q⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨p, _, rfl⟩ := lim_val g q
    have : (reads (c.lim B)).dig a = H (216 + 15) ([u].map .ofNat) := by
      show c.dn (Option.getD _ 0) = _; rw [e, g.num.2]; exact W4.ofNat_toNat _
    exact this ▸ ⟨nc.ne p, e⟩
  match x, x', t, k with
  | none, none, _, _ => trivial
  | some a, none, t, k => exact (k a (.inl rfl)).1 t
  | none, some a, t, k => exact (k a (.inr rfl)).1 t
  | some a, some b, t, k => exact dig_binds (lim_nc g nc) (k a (.inl rfl)).2 (t.1 ▸ (k b (.inr rfl)).2)
end
variable {E : Type} {c : Cf W4 E} {H}
abbrev Scr (E : Type) := (Nat × Bool × Sec E) × W4 × Int
def Scr.eff (c : Cf W4 E) (a : Scr E) : Eff Nat := (a.1.2.2.tx c a.1.1 a.2.1 a.2.2 0).eff
/-- id i left at lane height n by witness q of tx f, in the bytes of that block; mu is f's, and holds txid m -/
def LeftBy (c c' : Cf W4 E) (lv : List (LBlk W4)) (i : Nat) (m : W4) (n mu : Nat) (f : Tx Nat E) (q : In Nat E) : Prop :=
  ∃ y r b z, y :: r <:+ lv ∧ n = 1 + r.length ∧ c.dec y.1 = some b ∧ f ∈ txs c' b y.2.1 ∧ q ∈ f.ins ∧ q.id = i ∧
    hMu c'.P f.eff = some mu ∧ c'.P.h 16 [c.branch b.y, z, m.toNat] = some f.ctx
/-- screen a gives message msg to a lane key -/
def Gives (c c' : Cf W4 E) (a : Scr E) (msg : Nat) : Prop := a.1.2.1 = false ∧ (a.1.2.2.ctx c a.1.1 a.2.1).isSome ∧
  ∃ mu lam, hMu c.P (a.eff c) = some mu ∧ c'.P.h tMsg [mu, lam] = some msg
/-- the device's lane message, its last call listed -/
theorem gives_of {B y x m v lam msg} (h : laneMsg c y x m v lam = some msg) (k : ∀ mu ∈ hMu c.P (x.tx c y m v 0).eff, (tMsg, [mu, lam]) ∈ B) :
    Gives c (c.lim B) ((y, false, x), m, v) msg := by
  simp only [laneMsg, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, a, mu, b, d⟩ := h
  exact ⟨rfl, Option.isSome_of_eq_some a, mu, lam, b, (lim_h (k mu b)).trans d⟩
/-- What the lane gives. Sh: (section, txid, vbal) opened on honest screens. c' is c limited to the listed calls. -/
structure LaneSafe (o : Ops W4) (P : Par) (c c' : Cf W4 E) (Sh : List (Scr E)) (ls : List Bytes)
    (ch : List (Blk W4 × List (Mt W4))) (s : _root_.Lane.St Nat) : Prop where
  paid : Paid o (reads c') (TransparentLane.Sg c' (lblks o P ls ch)) (TransparentLane.val c') (iss c) (lblks o P ls ch)
  held : (reads c').Held (made c') (TransparentLane.val c') (lblks o P ls ch)
  /-- all value on the lane + the pool's counter never pass the subsidy; both are at least 0 -/
  total : 0 ≤ counter ch ∧ 0 ≤ TransparentLane.laneValue s ∧
    TransparentLane.laneValue s + counter ch ≤ (((range ch.length).map fun n => c.P.sub (1 + n)).sum : Nat)
  due : ∀ y r, y :: r <:+ lblks o P ls ch → ∃ u b, (laneBuilt o c).Run r u ∧ c.dec y.1 = some b ∧
    ∃ x ∈ ((reads c).read y.1).2.getLast?, c.P.must u.ht <+: x.2.2.outs
  /-- An input leaves through a leaf of its address's policy (Lane.quorum counts the members) on H(mu, leaf);
      a screen that gives such a message was on this txid and this effect. Fil fixes no height or
      coinbase bit: the wait is `mature`. -/
  auth : ∀ y ∈ lblks o P ls ch, ∀ x ∈ (reads c').secs y, ∀ e, Fil c'.P e → e.id ∈ (reads c').ids x.1 →
    ∃ n mu f q, LeftBy c c' (lblks o P ls ch) e.id x.2.1 n mu f q ∧
      (∀ lam msg, c'.P.h tMsg [mu, lam] = some msg → ∀ a ∈ Sh, Gives c c' a msg → a.2.1 = x.2.1 ∧ a.eff c = f.eff) ∧
      (q.tris.any fun u => !c.P.isLock u.alg) = true ∧
        ∀ pol rho t, polRoot c'.P pol = some rho → c'.P.h tO [rho, t] = some e.w →
          ∃ e' l lam msg, leafHash c'.P l = some lam ∧ c'.P.h tMsg [mu, lam] = some msg ∧ _root_.Lane.Via c'.P pol n msg e' q l
  /-- open coinbase outputs wait c.P.wait blocks (mints into the pool do not) -/
  mature : ∀ y r, y :: r <:+ lblks o P ls ch → ∀ x ∈ (reads c').secs y, x.1.2.1 = true → ∀ y' r' b, y' :: r' <:+ lblks o P ls ch → c.dec y'.1 = some b →
    ∀ f ∈ txs c' b y'.2.1, ∀ q ∈ f.ins, q.id ∈ (made c' x).map (·.1) → r.length + c.P.wait ≤ r'.length
  clean : NoCol c'.P
  /-- display = effects on the lane -/
  screen : ∀ Q d sd chk k en i q x r, pressN o (upP P Q) d sd (reads c) chk k en i q x = some r → (q.fee.isSome || i.isSome) →
    (∀ a ∈ x, (a, q.hd.m o P, toInt q.hd.vbal) ∈ Sh ∧ (a.2.2.dig c).isSome) → ∀ b ∈ bodies (ch.map (·.1)), q.hd = b.toHd →
    (∃ t, r.2 = some (x, t) ∧ ∀ a ∈ x, (a.2.2.vin : Int) + toInt b.vbal - vO a.2.2.outs ≤ t) ∧ ∃ y ∈ lblks o P ls ch, ∃ x', (⟨b.m o P, b.lane, b.coin, toInt b.vbal, b.fee.toNat⟩, x') ∈ y.2.1.zip ((reads c').read y.1).1 ∧
      Same x x' ∧ Tied o (reads c') (TransparentLane.Sg c' (lblks o P ls ch)) y (b.m o P) (toInt b.vbal) x x'
theorem one_place {α β} {f : α → List β} {l r r' : List α} {y y' i} (n : (l.flatMap f).Nodup) (a : y :: r <:+ l) (b : y' :: r' <:+ l)
    (p : i ∈ f y) (q : i ∈ f y') : y = y' ∧ r = r' := by
  induction l with
  | nil => simp at a
  | cons z l ih =>
    have n := nodup_append.1 (flatMap_cons ▸ n)
    rcases suffix_cons_iff.1 a with u | u <;> rcases suffix_cons_iff.1 b with v | v
    · exact cons.inj (u.trans v.symm)
    · exact (n.2.2 _ ((cons.inj u).1 ▸ p) _ (mem_flatMap.2 ⟨_, v.subset (.head _), q⟩) rfl).elim
    · exact (n.2.2 _ ((cons.inj v).1 ▸ q) _ (mem_flatMap.2 ⟨_, u.subset (.head _), p⟩) rfl).elim
    · exact ih n.2.1 u v
theorem matured {o lv s vl} (on : c.off = 0) (h : (laneBuilt o c).Run lv s) (k : (reads c).Held (made c) vl lv)
    (y r) (a : y :: r <:+ lv) (x) (mx : x ∈ (reads c).secs y) (cb : x.1.2.1 = true) (y' r' b) (a' : y' :: r' <:+ lv) (d : c.dec y'.1 = some b)
    (f) (mf : f ∈ txs c b y'.2.1) (q) (mq : q ∈ f.ins) (m : q.id ∈ (made c x).map (·.1)) : r.length + c.P.wait ≤ r'.length := by
  obtain ⟨_, _, g⟩ := (laneBuilt_born on h).2 y' r' b a' d f mf
  obtain ⟨e, ei, bn, ok⟩ := g q mq
  have n : (lv.flatMap fun y => ((reads c).secs y).flatMap fun x => (made c x).map (·.1)).Nodup := by
    have := k.1; rw [map_flatMap] at this; exact (funext fun _ => map_flatMap ..) ▸ this
  obtain ⟨z, t, a1, ht, u, mu, c1, m1⟩ := bn
  have m1 : q.id ∈ (made c u).map (·.1) := ei ▸ mem_map_of_mem (mem_map_of_mem (f := fun m : Nat × Out Nat => (m.1, m.2.v)) (mem_filter.2 ⟨m1, rfl⟩))
  obtain ⟨rfl, rfl⟩ := one_place n a (a1.trans a') (mem_flatMap.2 ⟨_, mx, m⟩) (mem_flatMap.2 ⟨_, mu, m1⟩)
  obtain ⟨_, _, e1⟩ := append_of_mem mx; obtain ⟨_, _, e2⟩ := append_of_mem mu
  obtain ⟨p, rfl⟩ := a
  rw [flatMap_append, flatMap_cons] at n
  cases (one_place (nodup_append.1 (nodup_append.1 n).2.1).1 ⟨_, e1.symm⟩ ⟨_, e2.symm⟩ m m1).1
  have := key_mature ok (c1.trans cb); omega
/-- the node's calls, the screens' calls, further calls Bx (honest policies) -/
def laneB (o : Ops W4) (c : Cf W4 E) (Sh : List (Scr E)) (Bx : List (Cl Nat)) (lv : List (LBlk W4)) : List (Cl Nat) :=
  TransparentLane.laneC o c lv ++ Sh.flatMap (cSec c) ++ Bx
theorem lane_safe {o P Sh Bx ls ch s} (g : LaneTies c H) (on : ∀ k, P.off k = false) (h : LaneRun o P (laneBuilt o c) ls ch s)
    (nc : NC H (zero o) ((laneB o c Sh Bx (lblks o P ls ch)).map toW)) : LaneSafe o P c (c.lim (laneB o c Sh Bx (lblks o P ls ch))) Sh ls ch s := by
  generalize e : laneB o c Sh Bx (lblks o P ls ch) = B at nc ⊢
  obtain ⟨⟨b1, b3⟩, _⟩ : (_ ⊆ B ∧ _ ⊆ B) ∧ _ ⊆ B := by simpa only [laneB, append_subset] using (e ▸ Subset.refl _ : laneB o c Sh Bx (lblks o P ls ch) ⊆ B)
  have r := (run_lim h.run.1 b1).1
  have p := (laneBuilt_paid (c := c.lim B) g.on (lim_nc g nc) r (suffix_refl _)).1
  have hl := laneBuilt_held (c := c.lim B) g.on (lim_nc g nc) r
  refine ⟨p, hl, ⟨(paid_fresh h.run.2 p).2, outside_pos _, Int.le_trans (h.total (I := fun _ => True) (ok := fun _ => True)
    ⟨trivial, fun _ _ _ _ _ _ _ _ a => ⟨trivial, Int.le_of_eq (laneBuilt_funds g.on a)⟩⟩ fun _ _ => trivial).2 (Int.le_of_eq (Int.zero_add _))⟩, laneBuilt_payees g.on h.run.1,
    fun y my x mx e fe ie => ?_, matured (c := c.lim B) g.on r hl, lim_nc g nc, fun Q d sd chk k en i q x r' pr f sh b mb hd => ?_⟩
  · obtain ⟨y', _, b, sf, db, tx, mt, q, mq, mu, e', z, a1, a2, a3, a4, a5, a6⟩ := p.sig y my x mx _ ie
    have N := lim_nc g nc
    have w := fil_one N a5 fe a4
    refine ⟨_, mu, tx, q, ⟨y', _, b, z, sf, rfl, db, mt, mq, a3, a2, g.up ▸ a1⟩, fun _ msg u2 a ma ⟨cb, cx, mu', _, m1, m2⟩ => ?_, ?_⟩
    rotate_left
    · simp only [keyOk, Bool.and_eq_true] at a6
      exact ⟨a6.2, fun _ _ _ hp hw => let ⟨_, l, msg, ⟨lam, u1, u2⟩, u3⟩ := opens_via N hp (w ▸ hw) a6.1; ⟨e', l, lam, msg, u1, u2, u3⟩⟩
    have sb : cSec c a ⊆ B := fun _ z => b3 (mem_flatMap.2 ⟨_, ma, z⟩)
    cases (cons.inj (N.h m2 u2).2).1
    have ef := mu_inj N ((mu_lim (by simpa [TransparentLane.item, cb, Item.eff, Scr.eff] using (append_subset.1 (append_subset.1 sb).2).1)).trans m1) a2
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 cx
    have : d = tx.ctx := by rw [← show _ = tx.ctx from congrArg Eff.ctx ef]; simp [Scr.eff, Sec.tx, Tx.eff, hd]
    have := (N.h ((sec_lim sb).2.1.trans hd) (this ▸ a1)).2
    simp only [cons.injEq, show (c.lim B).up = W4.toNat from g.up] at this
    exact ⟨W4.toNat_inj this.2.2.1, ef⟩
  obtain ⟨t, u, ev⟩ := (pressN_inv _ (upP P Q) _ _ _ on pr).2.1 f
  refine ⟨⟨t, ev, fun a m => by cases m; exact (congrArg Hd.vbal hd :) ▸ surplus_ge u⟩, ?_⟩
  have l := fun a m => sec_lim (B := B) fun _ z => b3 (mem_flatMap.2 ⟨_, (sh a m).1, z⟩)
  have u : (reads (c.lim B)).surplus o P q.hd x = some t := by
    cases x with
    | none => exact u
    | some a =>
      have e1 : (TransparentLane.reads (c.lim B)).dig a = (TransparentLane.reads c).dig a := congrArg (fun x : Option Nat => c.dn (x.getD 0)) (l a rfl).1
      exact (congr (congrArg (fun (x : W4) (y : List (Mt W4)) => if q.hd.lane == x && q.hd.coin == ((TransparentLane.reads c).ids a).headD 0 && !((TransparentLane.reads c).ids a).contains 0 then
        some (((TransparentLane.reads c).vin a : Int) + toInt q.hd.vbal - (TransparentLane.reads c).out a - worth y) else none) e1) (l a rfl).2.2.1).trans u
  obtain ⟨y, my, x', z, t⟩ := body_tied h.run.2 p mb (hd ▸ u :)
  refine ⟨y, my, x', z, tied_same g nc t fun a => Or.rec (fun m => (l a m).1 ▸ (sh a m).2) fun m => ?_, t⟩
  cases m
  exact (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (run_whole (c := c.lim B) g.on r y my _ (mem_append_left _ (mem_filterMap.2 ⟨_, z, rfl⟩)))).1).1
/-- The device (pressL): what it showed of the lane is what was mined, and lane keys sign only on such a screen -/
theorem LaneSafe.pressL {o P c' Sh ls ch s Q d sd chk k en i own q x r} (h : LaneSafe o P c c' Sh ls ch s) (g : LaneTies c H) (z : zero o = .ofNat 0)
    (on : ∀ k, P.off k = false) (e : pressL o (upP P Q) d sd (reads c) chk k en i own q x = some r) (sh : ∀ a ∈ x, (a, q.hd.m o P, toInt q.hd.vbal) ∈ Sh) :
    (∀ m ∈ r.2, m = q.hd.m o P ∧ r.1.2.isSome ∧ x.isSome) ∧ ((q.fee.isSome || i.isSome) ∨ r.1.2.isSome → ∀ b ∈ bodies (ch.map (·.1)), q.hd = b.toHd →
      (∃ t, r.1.2 = some (x, t) ∧ ∀ a ∈ x, (a.2.2.vin : Int) + toInt b.vbal - vO a.2.2.outs ≤ t) ∧ ∃ y ∈ lblks o P ls ch, ∃ x',
        (⟨b.m o P, b.lane, b.coin, toInt b.vbal, b.fee.toNat⟩, x') ∈ y.2.1.zip ((reads c').read y.1).1 ∧ Same x x' ∧
        Tied o (reads c') (TransparentLane.Sg c' (lblks o P ls ch)) y (b.m o P) (toInt b.vbal) x x') := by
  obtain ⟨u, n, m⟩ := pressL_inv _ (upP P Q) _ _ _ (on _) e
  refine ⟨m, fun f => h.screen _ _ _ _ _ _ _ _ _ _ u (f.elim id fun f => ?_) fun a t => ⟨sh a t, Option.isSome_iff_ne_none.2 fun v => n a t ?_⟩⟩
  · unfold pressN at u
    split at u
    · next t => exact (Bool.and_eq_true_iff.1 t).2
    · obtain ⟨_, ⟨⟩, u⟩ := Option.bind_eq_some_iff.1 u; obtain ⟨_, _, u⟩ := Option.bind_eq_some_iff.1 u
      rw [← Option.some.inj u] at f; cases f
  · show c.dn (Option.getD _ 0) = _; rw [v, g.num.2, z]; rfl
/-- The lane alone: all that the pool needs of it and LaneSafe, or two distinct inputs on which SHA-256 agrees. -/
theorem lane_break {o P ls ch s ln} (g : LaneTies c (shaH ln)) (on : ∀ k, P.off k = false) (Sh) {Bx} (sx : Sm Bx) (h : LaneRun o P (laneBuilt o c) ls ch s) :
    let BL := laneB o c Sh Bx (lblks o P ls ch)
    OrBreak shaW (shaIn ln) (shaH ln) (zero o) (BL.map toW) ([] : List Unit) (fun _ => []) (Fresh ch ∧ LaneSafe o P c (c.lim BL) Sh ls ch s) :=
  (orBad fun nc => have l := lane_safe g on h (nc.mono (subset_append_left ..)); ⟨(paid_fresh h.run.2 l.paid).1, l⟩).enc (·.1 < 256) (fun _ _ => sha_eq ..)
    (fun _ _ => shaIn_inj) (forall_mem_map.2 fun x m => Nat.add_lt_add_left (Sm_app (Sm_app sm_lane (Sm_flat sm_sec)) sx x m) 216) nofun
variable {net chid pk Kp P a} {v : Nat → Dial} (k : DialOk P v) {Ver : W4 × W4 → Prop} {X : List (Ub W4)} (tr : AllTrue (famQ net chid pk Kp a k) Ver X)
  {ch : List (Blk W4 × List (Mt W4))} {s : St W4 (Win W4 × Ch W4) × _root_.Lane.St Nat} {B : List (Call W4)} (hB : Tg B)
  {hon : Hon W4} (ho : hon.Ok a (famQ net chid pk Kp a k))
include tr hB ho
/-- The end, with the built lane. Left: the back end's Knows, Ver, the lane's own signature tests (in Sg). -/
theorem whole_lane {ln} (g : LaneTies c (shaH ln)) (Sh) {Bx} (sx : Sm Bx) {L Check xs} (h : AcceptedN (opsQuadK net chid pk Kp) P ((v 0).h P) (famQ net chid pk Kp a k).sch L
    (laneBuilt (opsQuadK net chid pk Kp) c) Check xs ch s) :
    let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k; let J := P.x ch.length + 2
    let C := clear1 F ch ++ (stmtC (o := o) F.at' L ch ++ B ++ hon.calls a F J); let ls := xs.map (·.2.1); let BL := laneB o c Sh Bx (lblks o P ls ch)
    (NC o.H (zero o) (C ++ X.flatMap (cl1 a F)) → Knows o F.at' L Check (xs.map (·.2.2)) ch (Ans o X L)) →
    OrBreak shaW (shaIn ln) (shaH ln) (zero o) (BL.map toW) ([] : List Unit) (fun _ => [])
      (OrBreak Kp (fun c => lanesQuad pk c.1 c.2) o.H (zero o) (clear2 F ch) X (cl2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C X (cl1 a F)
        (hon.Safe o P ((v 0).h P) a Ver J ch ∧ LaneSafe o P c (c.lim BL) Sh ls ch s.2))) := fun u =>
  (lane_break g k.base.1.on Sh sx h.split.2).imp fun l => (whole_N k tr hB ho h (fun _ _ => l.1) u).imp (·.imp (And.imp_right fun _ => l.2))
/-- at the node, for back ends that lift (any check whose accepted blocks pass the pool's rules and the lane's) -/
theorem node_built_lane {ln Ln ls} (g : LaneTies c (shaH ln)) (Sh) {Bx} (sx : Sm Bx)
    (h : NodeO (opsQuadK net chid pk Kp) P ((v 0).h P) (famQ net chid pk Kp a k).sch Ln ch s.1) (r : LaneRun (opsQuadK net chid pk Kp) P (laneBuilt (opsQuadK net chid pk Kp) c) ls ch s.2) :
    let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k; let J := P.x ch.length + 2; let C := clear1 F ch ++ (B ++ hon.calls a F J)
    let BL := laneB o c Sh Bx (lblks o P ls ch)
    (NC o.H (zero o) (C ++ X.flatMap (cl1 a F)) → ∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, ∀ f ∈ y.1.facts o (F.at' r.length) y.2.2, Backed F X r.length f) →
    OrBreak shaW (shaIn ln) (shaH ln) (zero o) (BL.map toW) ([] : List Unit) (fun _ => [])
      (OrBreak Kp (fun c => lanesQuad pk c.1 c.2) o.H (zero o) (clear2 F ch) X (cl2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C X (cl1 a F)
        (hon.Safe o P ((v 0).h P) a Ver J ch ∧ LaneSafe o P c (c.lim BL) Sh ls ch s.2))) := fun u =>
  (lane_break g k.base.1.on Sh sx r).imp fun l => (whole_node k tr hB ho h fun nc => ⟨l.1, u nc⟩).imp (·.imp (⟨·, l.2⟩))
end LedgerRules.Safe
#print axioms LedgerRules.Safe.lane_break
#print axioms LedgerRules.Safe.whole_lane
