import Ogive.Proof.Three.DirectList
import Ogive.Proof.Three.TidyShapeStep
/-! # The first pass at a closing, and the steps keep the tie -/
noncomputable section
namespace Ogive.Three.Proof.Directing
open Classical Finset Function Common Common.Hop Three.Front Naming
variable {Γ : Setting} {g : Table Γ} {A : Mat} {w : Written Γ} {x₀ : Option Pair} {β β' : Books Γ} {e e' : Extra Γ} {lv : Hash → Option (List Bool)} {v : Way}
  {i : Γ.Party} {P : Pool Γ} {pid d : Hash} {l : Listed (Ask .three Γ)} {rq : Request Γ} {k : (Γ.Party → Pair) × Vec 6 Fq} {T : Tables Γ}

theorem leaves_eval {Z α : Type} {V : Z → Type} {Q : α → Prop} (G : (z : Z) → V z) {p : Prog Z V α} (h : Leaves Q p) : Q (Hop.eval G p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact ih _ (h _)
  | ask z k ih => exact ih _ (h _)
theorem closing_first (Y : Tidy v β e) (C : TidyClosed v β) (I : Inv g A w x₀ β e lv) (hk : β.key = some k) (h : β.at i d = some (l, P)) (pre : Pre β e (.score i d rq))
    (c : (scored g A w β i P k.1 k.2 d l rq T).Closes P.S d (β.stages (i, d)).length rq) : let pl := picked g A w β i k.2 d l rq
    (firstBit pl.length fun m => pl[m.val]?.elim 0 fun z => verdictV g A w P.S (allOf k.1 x₀) z.2.1 z.2.2.c (g (.num d z.1))) = firstOf ((lv d).getD []) pl ∧
      (firstOf ((lv d).getD []) pl = none → Clean ((lv d).getD []) ((begun g A w β i d rq).2.2.1 + rq.sizes.1)) := by
  intro pl
  obtain ⟨coin, clean, -⟩ := closing_coin Y C I h pre c
  obtain ⟨b₁, -, -, cov⟩ := begun_eq (g := g) (A := A) (w := w) Y (at_some h).1 pre
  obtain ⟨-, -, -, hS, len⟩ := at_facts Y h
  have live := Y.lists.coined i d (by rw [b₁]; rfl)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((I.iso d).trans live)
  have pk : Picked l.places (begun g A w β i d rq).2.2.1 rq.sizes.1 pl := leaves_eval _ (lv_picks ..)
  have one (m x) (hx : l.places[m]? = some x) : Hop.eval (seenPub g w) (pick A k.2 d l (begun g A w β i d rq).1 m).run =
      (pickV g A k.2 l.mu x (g (.shf l.pid P.S d m))).map (x, ·) := by
    have := I.shift i d l (at_some h).1 live m (List.getElem?_eq_some_iff.1 hx).1
    rw [hS] at this
    rw [eval_pick, hx, Option.bind_some, coin, seenPub_pt, this, Option.getD_some, pickV, Option.map_bind]; simp only [steer_pub]; rfl
  have mem (z) : z ∈ pl ↔ z.1 ∈ List.range' (begun g A w β i d rq).2.2.1 rq.sizes.1 ∧
      Hop.eval (seenPub g w) (pick A k.2 d l (begun g A w β i d rq).1 z.1).run = some z.2 := by
    simp only [pl, picked, eval_picks, List.mem_filterMap, Option.map_eq_some_iff]
    exact ⟨fun ⟨m, a, y, b, c⟩ => c ▸ ⟨a, b⟩, fun ⟨a, b⟩ => ⟨_, a, _, b, rfl⟩⟩
  let b (m : ℕ) : Bool := l.places[m]?.elim false (bitV g A w (allOf k.1 x₀) k.2 l.pid P.S l.mu d m)
  have n64 : pl.length ≤ 64 := by
    have : pl.length ≤ (List.range' (begun g A w β i d rq).2.2.1 rq.sizes.1).length := by simp only [pl, picked, eval_picks]; exact List.length_filterMap_le ..
    rw [List.length_range'] at this; omega
  rw [hy, Option.getD_some] at clean ⊢
  have := first_eq (b := b) (places := pl) (n := rq.sizes.1) clean (fun m hm cl => by
      have hx := List.getElem?_eq_getElem (lt_of_lt_of_le hm cov)
      rw [I.bits i d l k y hk (at_some h).1 hy m _ hx cl, hS]; simp only [b, hx, Option.elim]) pk.1 (fun z hz => (pk.2 z hz).2.1) fun m h₁ h₂ hb => by
    have hx := List.getElem?_eq_getElem (lt_of_lt_of_le h₂ cov)
    simp only [b, hx, Option.elim_some, bitV] at hb
    rcases o : pickV g A k.2 l.mu l.places[m] (g (.shf l.pid P.S d m)) with _ | p
    · rw [o] at hb; cases hb
    · exact List.mem_map.2 ⟨(m, _, p), (mem _).2 ⟨List.mem_range'_1.2 ⟨h₁, h₂⟩, by rw [one m _ hx, o]; rfl⟩, rfl⟩
  refine ⟨?_, this.2⟩
  rw [this.1, firstBit_idx n64]
  refine findIdx_first fun j z hz _ => ?_
  have hz := List.mem_of_getElem? hz
  have hx := (pk.2 z hz).2.2
  obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 ((one _ _ hx).symm.trans ((mem z).1 hz).2)
  simp only [b, hx, Option.elim_some, bitV, hp, ← congrArg Prod.snd e]

theorem Inv.frame (Y : Tidy v β e) (I : Inv g A w x₀ β e lv) (key : β.key.isSome → β'.key = β.key) (pools : ∀ p, (β.pools p).isSome → β'.pools p = β.pools p)
    (sent : β'.sent = β.sent) (lists : β'.lists = β.lists) (live : β'.live = β.live) (stages : β'.stages = β.stages) (closed : β'.closed = β.closed)
    (coined : e'.coined = e.coined) : Inv g A w x₀ β' e' lv where
  iso := live ▸ I.iso
  fail := fun i pid a K x P h hP => by
    rw [sent] at h
    obtain ⟨P', h', -⟩ := Y.blocks.sent i pid a K x h
    rw [pools pid (by rw [show β.pools pid = some P' from h']; rfl)] at hP
    exact I.fail i pid a K x P h hP
  coin := lists ▸ coined ▸ I.coin
  shift := lists ▸ live ▸ I.shift
  bits := fun i d l k y hk h => by
    rw [lists] at h
    obtain ⟨P, hP, -⟩ := Y.lists.lists i d l h
    rw [key (Y.blocks.pools _ P hP).2.1] at hk
    exact I.bits i d l k y hk h
  early := closed ▸ stages ▸ I.early
/-- The calls that need no more than the shape of their results. -/
def Plainly : Op Γ → Prop | .commit .. | .coin .. | .score .. | .list .. => False | _ => True
theorem Inv.next {a x r} (named : v.named) (Y : Tidy v β e) (I : Inv g A w x₀ β e lv) (pre : Pre β e x) (p : Plainly x) (n : Next v a x₀ β e x r β' e') (f : e'.Fine) :
    Inv g A w x₀ β' e' lv := by
  cases n with
  | dead h => exact absurd f h
  | idle => exact I
  | deal => exact I.frame Y (fun h => by rw [show β.key = none from pre] at h; cases h) (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl
  | toss pid =>
    refine I.frame Y (fun _ => rfl) (fun q h => ?_) rfl rfl rfl rfl rfl rfl
    have : q ≠ pid := fun c => by rw [c, pre.2.1] at h; cases h
    simp only [update_of_ne this]
  | commitNo | commit | list | opening | coin | scoreDigest | scoreName | close => exact p.elim
  | releaseDigest _ _ _ _ _ _ h | releaseLast _ _ _ _ _ _ _ h => exact absurd named h
  | _ => exact I.frame Y (fun _ => rfl) (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl
theorem Inv.commit {a K x} (Y : Tidy v β e) (I : Inv g A w x₀ β e lv) (h : β.seat i pid = some P) (pre : Pre β e (.commit i pid a K)) :
    Inv g A w x₀ (commitV g A w β e i P pid a K x).2.1 (commitV g A w β e i P pid a K x).2.2 lv := by
  unfold commitV
  cases padsOf K x.2 with
  | none => exact I.frame Y (fun _ => rfl) (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl
  | some pad =>
    simp only [Option.elim]; split_ifs with c
    · exact I.frame Y (fun _ => rfl) (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl
    refine ⟨I.iso, fun i' pid' a' K' x' P' hs hP t ht q hq => ?_, I.coin, I.shift, I.bits, I.early⟩
    by_cases eq : (i', pid', a') = (i, pid, a)
    · cases eq
      simp only [update_self, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, -⟩ := hs
      obtain ⟨P₀, h₀, e₀, s⟩ := seat_p h
      obtain rfl : P₀ = P' := Option.some.inj (h₀.symm.trans hP)
      obtain ⟨P₁, h₁, sits, -, k64, -⟩ := pre
      obtain rfl : P₁ = P₀ := Option.some.inj ((show β.pools pid = some P₁ from h₁).symm.trans h₀)
      have eS : P.S = P₁.S := by rw [e₀]
      have inj : Injective P₁.S := StrictMono.injective (Y.blocks.pools _ _ h₀).1
      obtain rfl : q = P.p := inj (hq.trans ((congrFun eS _).symm.trans (s sits.2)).symm)
      intro hid
      have : ¬ failV g A w P.S pid P.toss (a + t) P.p := fun f => c ⟨⟨t, by omega⟩, P.p, ⟨ht, (fin3 _).1⟩, f⟩
      rw [failV, eS, if_pos hid, show P.toss = P₁.toss by rw [e₀]] at this
      simpa using this
    · exact I.fail i' pid' a' K' x' P' ((update_of_ne eq _ _).symm.trans hs) hP t ht q hq
theorem Inv.coinR {c} (Y : Tidy v β e) (I : Inv g A w x₀ β e lv) (h : β.at i d = some (l, P)) :
    Inv g A w x₀ (coinR g A w β e i P l.pid d c).2.1 (coinR g A w β e i P l.pid d c).2.2 lv := by
  unfold Directing.coinR; split_ifs with t
  swap; · exact I
  refine ⟨I.iso, I.fail, fun i' d' l' c' q hl hc hq => ?_, I.shift, I.bits, I.early⟩
  by_cases eq : (i', d') = (i, d)
  · cases eq
    obtain rfl : l = l' := Option.some.inj ((at_some h).1.symm.trans hl)
    obtain ⟨S, seat, -, hS, -⟩ := at_facts Y h
    simp only [update_self, Option.some.injEq] at hc
    rw [hS] at hq ⊢
    rw [StrictMono.injective S (hq.trans seat.symm), ← hc]; exact t.2
  · exact I.coin i' d' l' c' q hl ((update_of_ne eq _ _).symm.trans hc) hq
end Ogive.Three.Proof.Directing
