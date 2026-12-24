import MoulinCores.Witness.Engine.Honest.Batch
import MoulinCores.Proof.Lift.Basics
import MoulinCores.Proof.Circuits.Bits

/-! # An honest batch passes, and all signers take it -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Wired
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {c : p.Crew} {N : Counts} {H : Bytes → Out}
  {T : (z : Wire.Table F.rings) → z.Val} {hash : (z : (F.setting ∅ C').Hash) → Hash.Ans _ z} {key : Key} {all : Bool}
  {s : F.Home ∅ C'} {f : (F.setting ∅ C').Func} {k : Program} {n : ℕ} {g g₁ : F.Dg}

section Facts
variable {C : Finset p.Party} {o : F.Order} {L : F.Layout C C'} {h : (F.setting C C').Hand} {w : p.Party → F.Index → Vec 6 Fq} {e : F.Values}
theorem gamma_larger (ξ : Fq) : ((∑ i, gammaWeight i * (spell (larger ξ) (.inl i)).val : ℕ) : Fq) = ξ := by
  have := Proof.gamma_eq fun i => spell (larger ξ) (.inl i) = 1
  have v (b : Circuits.Bit) : (decide (b = 1)).toNat = b.val := by revert b; decide
  simp only [v] at this
  have n : ∑ i : Fin 23, 2 ^ i.val * (spell (larger ξ) (.inl i)).val = larger ξ := Circuits.number_bitAt (larger ξ).2
  rw [this, n, ← tie, (encodes.1 ξ).1, ZMod.natCast_zmod_val]
theorem gap_zero (ok : F.Ok) (st : ∀ j ∈ (o.program' L).preparers, (o.program' L).Stands h w e j) : (o.program' L).gap h e = 0 := funext fun ⟨_, x⟩ => by
  rw [gap_eq]
  split_ifs with hx
  · have bit (i : Fin 23) : inputBit o h.t ((o.program' L).before 2 e) x (.inl i) = spell (larger (part h.t (o.dealer x) (·.1.xi x))) (.inl i) := by
      rw [inputBit, before_uses (x := .input x (.inl i)) hx Nat.one_lt_two, st _ ((ok.roles o.crew).2.2.1 _ _ _ _) _ _ (role_input hx),
        truth_inputAt h w e hx, add_sub_cancel]
    simp only [bit, gamma_larger, sub_self, Pi.zero_apply]
  · rfl
theorem pub_cases (r : ℕ) (x : F.Spot) (hc : cls x ≠ .input ∧ cls x ≠ .kept ∧ cls x ≠ .loose) :
    (o.program' L).pub ((o.program' L).before (r + 1) e) x = 0 ∨
      Uses o x ∧ (o.program' L).round x ≤ r ∧ (o.program' L).pub ((o.program' L).before (r + 1) e) x = e x := by
  by_cases u : Uses o x
  · rw [pub_uses u hc, Program.before]; split_ifs with z
    exacts [.inr ⟨u, Nat.le_of_lt_succ z, rfl⟩, .inl rfl]
  · exact .inl (by simp only [Program.pub, role_idle u])
theorem tests_hold (ok : F.Ok) (hV : (o.program' L).Values h) (r : ℕ)
    (tr : ∀ x, (o.program' L).round x ≤ r → (o.program' L).Checked x → e x = (o.program' L).truth h w e x)
    (su : ∀ x, (o.program' L).round x ≤ r → (o.program' L).IsSum (.prog x) → ∃ m, e x = rule F C' x m) :
    (o.program' L).test r ((o.program' L).pub ((o.program' L).before (r + 1) e)) := by
  have even {m : ℕ} (ϱ : ZMod (2 ^ (m + 1))) : parity (Circuits.square ϱ) = 0 := (Proof.lifted m).2.1 ϱ
  have zero {m : ℕ} : parity (0 : ZMod (2 ^ (m + 1))) = 0 := by simp [parity]
  refine ⟨fun _ a => ⟨fun i => ⟨?_, fun b => ?_⟩, fun b => ?_⟩, fun _ a i => ?_⟩
  · rcases pub_cases (o := o) (L := L) (e := e) r (.sign a i) (by simp [cls]) with z | ⟨u, le, z⟩ <;> rw [z]
    exacts [zero, by rw [tr _ le (.inr ⟨_, _, _, role_sign u⟩), truth_sign w e hV u]; exact even _]
  · rcases pub_cases (o := o) (L := L) (e := e) r (.square a i b) (by simp [cls]) with z | ⟨u, le, z⟩ <;> rw [z]
    exacts [zero, by rw [tr _ le (.inr ⟨_, _, _, role_square u⟩), truth_square w e hV u]; exact even _]
  · rcases pub_cases (o := o) (L := L) (e := e) r (.root a b) (by simp [cls]) with z | ⟨u, le, z⟩ <;> rw [z]
    exacts [zero, by rw [tr _ le (.inr ⟨_, _, _, role_root u⟩), truth_root w e hV u]; exact even _]
  · unfold Order.reply
    rcases pub_cases (o := o) (L := L) (e := e) r (.terms a) (by simp [cls]) with z | ⟨u, le, z⟩ <;> rw [z]
    · exact Nat.two_pow_pos _
    · obtain ⟨m, hm⟩ := su _ le ⟨_, _, _, _, _, _, rfl, role_terms u⟩
      have sz := ok.engine.1.sizes
      have : 2 ^ p.r₂ ≤ 2 ^ 13 := Nat.pow_le_pow_right two_pos (by omega)
      rw [hm, rule, ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans_lt (Nat.mod_lt _ (Nat.two_pow_pos _))
end Facts

theorem loc_pass_congr {B B' : Book p} {j} (h : loc B j = loc B' j) (n r) : loc (B.pass n r j) j = loc (B'.pass n r j) j := by
  simp only [loc, Loc.mk.injEq] at h
  simp only [loc, Book.pass, Book.setStatus, update_self, h]

/-- The signers take their results. -/
theorem meet_collects {r : MoulinCores.Request p} {out : p.Party → (F.setting ∅ C').Result} (at' : s.desk.book.requests[n]? = some r)
    (fr : s.batch g = none) (one : r.size = 1) (h : ∀ j ∈ p.signers c, s.runs j (n + 1) = some n ∧ s.desk.book.status j n = .joined ∧
      f.stand j (n + 1) = .passed (out j) ∧ (out j).digest = g) (ne : (p.signers c).Nonempty) :
    Meet all (lawWith (step X N H T hash key) ((p.signers c).toList.forM fun j => do let _ ← ask (.inr (.collect j (n + 1)))) (s, f)) fun x =>
      ∃ B rs, x.2 = ({ s with toFront := { s.book B with batch := update s.batch g (some n) }, results := rs }, f) ∧
        (B.key = s.desk.book.key ∧ B.tops = s.desk.book.tops ∧ B.opens = s.desk.book.opens ∧ B.releases = s.desk.book.releases ∧
          B.requests = s.desk.book.requests ∧ B.tries = s.desk.book.tries) ∧ (r.program = .attempts → (n, 0) ∈ B.rounded) ∧
        (∀ j, loc B j = if j ∈ p.signers c then loc (s.desk.book.pass n r j) j else loc s.desk.book j) ∧
        ∀ j m, rs j m = if j ∈ p.signers c ∧ m = n then some (out j) else s.results j m := by
  refine (Meet.forM (Inv := fun l x => ∃ B bt rs, x = ({ s with toFront := { s.book B with batch := bt }, results := rs }, f) ∧
      (B.key = s.desk.book.key ∧ B.tops = s.desk.book.tops ∧ B.opens = s.desk.book.opens ∧ B.releases = s.desk.book.releases ∧
        B.requests = s.desk.book.requests ∧ B.tries = s.desk.book.tries) ∧
      (if l = [] then bt = s.batch else bt = update s.batch g (some n) ∧ (r.program = .attempts → (n, 0) ∈ B.rounded)) ∧
      (∀ j, loc B j = if j ∈ l then loc (s.desk.book.pass n r j) j else loc s.desk.book j) ∧
      ∀ j m, rs j m = if j ∈ l ∧ m = n then some (out j) else s.results j m) (p.signers c).toList []
    (fun l j rest x e ⟨B, bt, rs, hx, same, hb, lo, res⟩ => ?a)
    ⟨s.desk.book, s.batch, s.results, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp, by simp, by simp⟩).mono
    fun x _ ⟨B, bt, rs, hx, same, hb, lo, res⟩ => ?b
  case a =>
    obtain ⟨hj, hl, -⟩ := split_toList e
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h j hj
    have lj := lo j
    rw [if_neg hl] at lj
    subst hx
    rw [lawWith_seq, ask, lawWith_call, step_collect (n := n) (r := r) (out := out j) (by exact h₁)
      (by exact (congrArg (·[n]?) same.2.2.2.2.1).trans at') (by exact (congrArg (·.status n) lj).trans h₂) h₃, PMF.pure_bind]
    refine .ret ⟨{ B.pass n r j with rounded := (B.pass n r j).rounded ∪ {a | a.1 = n ∧ r.program = .attempts ∧ a.2 < r.size} },
      update bt (out j).digest (some ((bt (out j).digest).getD n)), update rs j (update (rs j) n (some (out j))), rfl, same, ?_, fun i => ?_,
      fun i m => ?_⟩
    · rw [if_neg (by simp), h₄]
      refine ⟨?_, fun e => .inr ⟨rfl, e, by simp [one]⟩⟩
      split_ifs at hb
      · simp [hb, fr]
      · simp [hb.1]
    · by_cases z : i = j
      · subst z; rw [if_pos (by simp)]; exact loc_pass_congr lj n r
      · exact (loc_pass _ z n r).trans ((lo i).trans (if_congr (by simp [z]) rfl rfl))
    · by_cases z : i = j
      · subst z
        by_cases z' : m = n
        · simp [z']
        · simp [z', res]
      · simp [z, res]
  case b =>
    rw [List.nil_append, if_neg (by simpa using ne.ne_empty)] at hb
    exact ⟨B, rs, hb.1 ▸ hx, same, hb.2, by simpa using lo, by simpa using res⟩

variable (X c hash key k n g g₁) in
/-- The state after batch `n`. If `y₀` holds noises, the signers have drawn them and all terms are zero. -/
structure After (y₀ : Option (p.Party → Pair)) (s : F.Home ∅ C') (f : (F.setting ∅ C').Func) (out : F.Values) (s' : F.Home ∅ C')
    (f' : (F.setting ∅ C').Func) : Prop where
  between : Between c key (n + 1) s' f'
  run : ∃ salt w e, let o := order c k g₁ salt; let P := o.program' (X.layout o); let rid := hash (.name (.inl o))
    let h := handOf (C' := C') key (f.hid rid)
    P.pub out = P.pub e ∧ P.TrueRun h w e ∧ Summed P (rule F C') h w (fun _ => ()) y₀.isSome e ∧ s'.orders = s.orders ++ [o] ∧
    (∀ j ∈ p.signers c, s'.results j n = some (resultOf P rid h e g j)) ∧ (∀ x, x ≠ rid → f'.records x = f.records x) ∧
    (∀ j ∈ F.preparers c, f'.stand j (n + 1) = .passed (resultOf P rid h e g j)) ∧
    ∀ y, y₀ = some y → k = .attempts → ∀ j ∈ p.signers c, ∀ a : F.Index, a.val = 0 → w j a = image key.1.2 (y j) ∧ s'.noise (n, 0) j = modq (y j).1
  book : let r := reqOf F c k ((s.batch g₁).getD n)
    s'.desk.book.requests = s.desk.book.requests ++ [r] ∧ s'.desk.book.tries = s.desk.book.tries + (if k = .attempts then 1 else 0) ∧
    (k = .attempts → (n, 0) ∈ s'.desk.book.rounded) ∧
    ∀ j ∈ p.signers c, loc s'.desk.book j = loc (((s.desk.book.mark j r.Carries (.locked n)).setStatus j n .joined).pass n r j) j
  kept : (∀ j m, m ≠ n → s'.results j m = s.results j m) ∧ s'.batch = update s.batch g (some n) ∧ f'.hid = f.hid ∧ ∀ g', g' ≠ g → f'.made g' = f.made g'
  stands : ∀ j m, m ≠ n + 1 → f'.stand j m = f.stand j m

variable (X c) in
/-- What follows the joins in a batch. -/
def closing (o : F.Order) (rid : F.Dg) (n : ℕ) (g : F.Dg) : F.RunPlayer ∅ C' F.Values := do
  let e ← (drive (o.program' (X.layout o)) (rule F C') rid (n + 1) g).via fun z => ask (.inr (.engine z))
  (p.signers c).toList.forM fun j => do let _ ← ask (.inr (.collect j (n + 1)))
  pure e
variable (X) in
/-- No program has a round after the weights. -/
def Flat : Prop := ∀ o : F.Order, (o.program' (X.layout o)).tail = 0
theorem flat_of (bare : F.tagged = false) : Flat X := fun _ => Depth.flat _ (.inl bare)
theorem meet_rest (D : Drives) {m : ℕ} (J : Joined X m) (fl : Flat X) (good : X.profile.Ok X.matching) (most : 0 < F.most) (y₀ : p.Party → Pair)
    (h : Between c key n s f) (dg : f.made g = none ∧ s.batch g = none)
    (zero : all = false → ∀ salt (w : p.Party → F.Index → Vec 6 Fq) (a : F.Index), k = .attempts → a.val = 0 →
      (∀ j ∈ p.signers c, w j a = image key.1.2 (y₀ j)) → let o := order c k g₁ salt; let P := o.program' (X.layout o)
      let h := handOf (C' := C') key (f.hid (hash (.name (.inl o))))
      ∀ (e : p.Party → F.Values) e', ∑ j ∈ p.signers c, P.privately j (P.own j h (w j)) (e j) () (.terms a) + P.summed h e' (.terms a) = 0)
    {salt a b d e} (hd : ∀ j ∈ F.preparers c, a j = n + 1 ∧ b j = n + 1) {s₂ f₂ w} : let o := order c k g₁ salt; let rid := hash (.name (.inl o))
    Joining key o n (reqOf F c k ((s.batch g₁).getD n)) rid (fresh X f o) (if all then none else some y₀) { s with salts := a }
      { f with count := b, salt := d, stood := e } (F.preparers c).toList s₂ f₂ w →
    Meet all (lawWith (step X N H T hash key) (closing X c o rid n g) (s₂, f₂)) fun x =>
      After X c hash key k n g g₁ (if all then none else some y₀) s f x.1 x.2.1 x.2.2 := by
  intro _ _ ⟨⟨d₂, re, st, hf, _, ho, hB, some', hst, hsm⟩, B, os, ru, no, hs, same, lst, lo, run⟩
  have roles := J.frame.roles c
  have ne : (p.signers c).Nonempty := card_pos.1 (by have := J.profile.sizes.1; have := J.profile.sizes.2.2 c; omega)
  have ne' : (F.preparers c).toList ≠ [] := by simpa using (ne.mono roles.1).ne_empty
  set o := order c k g₁ salt with ho'
  set rid := hash (.name (.inl o)) with hrid
  set P := o.program' (X.layout o) with hP
  set r := reqOf F c k ((s.batch g₁).getD n) with hr'
  let B₀ : (F.setting ∅ C').Record := { fresh X f o with priv := fun j => if j ∈ (F.preparers c).toList then some (w j) else none }
  have rec' : re rid = some B₀ := by
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (some' ne')
    rw [hz] at hB ⊢; exact congrArg some hB
  have gd := (good.good (.inl o) _ (if_pos most)).1
  have hand : B₀.hand (f₂.streams B₀.req.prog rid) = handOf key (f.hid rid) := by
    subst hf
    simp only [Record.hand, handOf, Func.streams, h.known.1, Option.getD_some, B₀, fresh, Order.request]
    congr 1
    · funext k' x; rw [reads_none]; rfl
    · funext k' x; rw [reads_none]; rfl
    · exact h.known.2.1.2
  have hV : P.Values (handOf key (f.hid rid)) := ⟨fun k' x => ⟨zero_mem _, by rw [hP, ho', reads_none]; rfl⟩, fun k' l => by
    cases k' with
    | short n => show (if n.val = 16 then _ else _) ∈ _; split_ifs; exacts [⟨_, rfl⟩, zero_mem _]
    | low | high => trivial
    | _ => exact l.elim⟩
  obtain ⟨j₀, hj₀⟩ := id ne
  rw [if_pos ⟨j₀, mem_toList.2 (roles.1 hj₀), hj₀⟩] at lst
  have dr := D _ X.profile X.matching hash P (rule F C') rid g (n + 1) (fun _ => ()) f₂ B₀ w all rfl gd.shape gd.meets rfl (fl _)
    ⟨⟨by rw [hf]; exact rec', rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, id, rfl⟩,
      fun j hj => ⟨if_pos (mem_toList.2 hj), by rw [hf]; exact hst j (mem_toList.2 hj)⟩, by rw [hf]; exact dg.1⟩
  simp only [hand] at dr
  replace dr := dr hV (fun _ _ => trivial) (fun e st _ => gap_zero J.frame st) (fun e tr su r _ _ => tests_hold J.frame hV r (fun x _ => tr x) fun x _ => su x)
    fun z x S term ws cut b hx e e' => by
      have u := uses_of_role (x := x) (by rw [hx]; nofun)
      have cl := class_role (L := X.layout o) u
      rw [hx] at cl
      cases x <;> cases b <;> simp [roleClass, cls] at cl
      rename_i a
      obtain rfl : S = p.signers c := by have := (role_terms u).symm.trans hx; cases this; rfl
      have ha : a.val = 0 := Nat.lt_one_iff.1 u.2
      exact zero z salt w a u.1 ha (fun j hj => ((run j (mem_toList.2 (roles.1 hj)) hj).2 y₀ (by simp [z]) u.1 a ha).1) e e'
  refine Meet.seq (Φ := fun x => x.2.1 = s₂ ∧ Ended P (rule F C') rid (n + 1) f₂ x.2.2 (handOf key (f.hid rid)) w (fun _ => ()) g (all = false) x.1)
    (by rw [law_engine]; exact .map (dr.mono fun _ _ z => ⟨rfl, z⟩)) fun ⟨out, s₃, f₃⟩ ⟨e₃, ⟨e', pb, tr, su, ps⟩, sm, ot⟩ => ?_
  dsimp only at e₃ pb ps sm ot ⊢
  subst e₃ hs hf
  have lo' (j) (hj : j ∈ p.signers c) := (lo j).trans (if_pos ⟨mem_toList.2 (roles.1 hj), hj⟩)
  refine (meet_collects (s := { ({ s with salts := a } : F.Home ∅ C') with
      toFront := { ({ s with salts := a } : F.Home ∅ C').book B with orders := os, runs := ru }, noise := no }) (n := n) (r := r) (g := g) (out := resultOf P rid (handOf key (f.hid rid)) e' g) (by simp [Front.book, lst.2.1, ← h.sizes.2]) dg.2 rfl
    (fun j hj => ⟨(run j (mem_toList.2 (roles.1 hj)) hj).1, (congrArg (·.status n) (lo' j hj)).trans (by simp [loc, Book.setStatus]),
      ps j (roles.1 hj), rfl⟩) ne).seq fun x ⟨B', rs, hx, same', ro, lo₂, res⟩ => .ret ?_
  rw [hx]
  refine ⟨⟨⟨same'.1.trans (same.1.trans h.keyed.1), h.keyed.2⟩, ⟨by simp [Front.book, lst.1, h.sizes.1], ?_⟩,
      fun j hj => ⟨(hd j hj).1, sm.2.2.2.1 ▸ (hd j hj).2⟩, fun j m hm => ?_,
      ⟨same'.2.1.trans (same.2.1.trans h.still.1), same'.2.2.1.trans (same.2.2.1.trans h.still.2.1),
        same'.2.2.2.1.trans (same.2.2.2.trans h.still.2.2.1), h.still.2.2.2⟩, sm.2.1.trans h.known.1, sm.2.2.1 ▸ h.known.2⟩,
    ⟨salt, w, e', pb, tr, by simpa using su, lst.1, fun j hj => (res j n).trans (if_pos ⟨hj, rfl⟩), fun x hx => (ot.1 x hx).trans (ho x hx), ps,
      fun y hy pr j hj a ha => (run j (mem_toList.2 (roles.1 hj)) hj).2 y hy pr a ha⟩,
    ⟨same'.2.2.2.2.1.trans lst.2.1, same'.2.2.2.2.2.trans lst.2.2, ro, fun j hj => ((lo₂ j).trans (if_pos hj)).trans (loc_pass_congr (lo' j hj) n r)⟩,
    ⟨fun j m hm => (res j m).trans (if_neg fun z => hm z.2), rfl, sm.1, ot.2.2⟩, fun j m hm => (ot.2.1 j m hm).trans (hsm j m hm)⟩
  · exact (congrArg List.length (same'.2.2.2.2.1.trans lst.2.1)).trans (by simp [h.sizes.2])
  · refine (congrArg (·.status m) (lo₂ j)).trans ?_
    have ne : m ≠ n := by omega
    have := h.idle j m (by omega)
    split_ifs with hj
    · refine (congrArg (·.status m) (loc_pass_congr (lo' j hj) n r)).trans ?_
      simpa [loc, Book.pass, Book.setStatus, Book.mark, ne] using this
    · exact (congrArg (·.status m) ((lo j).trans (if_neg fun z => hj z.2))).trans this

theorem meet_batch (D : Drives) {m : ℕ} (J : Joined X m) (fl : Flat X) (good : X.profile.Ok X.matching) (most : 0 < F.most) (y₀ : p.Party → Pair)
    (h : Between c key n s f) (new : ∀ o ∈ s.orders, o.program ≠ k) (room : s.desk.book.tries + (if k = .attempts then 1 else 0) ≤ N.tries)
    (free : ∀ j ∈ p.signers c, ∀ y, (reqOf F c k ((s.batch g₁).getD n)).Carries y → s.desk.book.Free j c y ∧ y.batch < n)
    (fr : ∀ salt, f.records (hash (.name (.inl (order c k g₁ salt)))) = none) (dg : f.made g = none ∧ s.batch g = none)
    (zero : all = false → ∀ salt (w : p.Party → F.Index → Vec 6 Fq) (a : F.Index), k = .attempts → a.val = 0 →
      (∀ j ∈ p.signers c, w j a = image key.1.2 (y₀ j)) → let o := order c k g₁ salt; let P := o.program' (X.layout o)
      let h := handOf (C' := C') key (f.hid (hash (.name (.inl o))))
      ∀ (e : p.Party → F.Values) e', ∑ j ∈ p.signers c, P.privately j (P.own j h (w j)) (e j) () (.terms a) + P.summed h e' (.terms a) = 0) :
    Meet all (lawWith (step X N H T hash key) (batch X c k n g g₁) (s, f)) fun x =>
      After X c hash key k n g g₁ (if all then none else some y₀) s f x.1 x.2.1 x.2.2 := by
  have roles := J.frame.roles c
  have ne : (p.signers c).Nonempty := card_pos.1 (by have := J.profile.sizes.1; have := J.profile.sizes.2.2 c; omega)
  have ne' : (F.preparers c).toList ≠ [] := by simpa using (ne.mono roles.1).ne_empty
  refine (meet_draws h).seq fun ⟨salt, x⟩ ⟨a, b, d, e, hx, hd⟩ => ?_
  dsimp only at hx hd ⊢
  subst hx
  refine (meet_starts (s := { s with salts := a }) (f := { f with count := b, salt := d, stood := e }) J.profile most y₀ h.keyed.1 h.sizes new
    (fun j => h.idle j n le_rfl) room free (fun j hj => ⟨(hd j hj).1, (hd j hj).2.1, (hd j hj).2.2.1, (hd j hj).2.2.2 ▸ h.known.2⟩) (fr salt)).seq
    fun ⟨rid', s₂, f₂⟩ ⟨hr, w, jn⟩ => ?_
  obtain rfl := hr ne'
  exact meet_rest D J fl good most y₀ h dg zero (fun j hj => ⟨(hd j hj).1, (hd j hj).2.1⟩) jn

end MoulinCores.Run.Honest
