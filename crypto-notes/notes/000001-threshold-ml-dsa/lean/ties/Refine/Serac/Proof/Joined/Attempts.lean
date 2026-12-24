import Refine.Serac.Proof.Joined.Hands
import Refine.Serac.Proof.Joined.Attempts.Items
import Refine.Serac.Proof.Joined.Attempts.Pass
/-! # Batches of attempts meet no halt (a read or a give out of place) -/
noncomputable section
namespace Refine.Serac.Proof.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open serac.party (Running)
open seed_engine (keys.Keys)
open Refine.NunatakCores (lists)
open Refine.Serac.Attempts (Prepares State carries)
variable [X : serac.Ext] {aes : Cipher}

namespace Att
/-- The state of a batch between two calls. -/
structure Holds (aes : Cipher) (sh : key.Share) (o : order.Order) (b : attempts.Batch) (y : State) (x : Batch.Party) (n : ℕ) : Prop where
  order : ∃ τ names, o.task = .Attempts τ names ∧ Attempts.Sized sh.group.profile names.deref ∧ y.carried = carries (lists names.val)
  base : ∃ A τ last, Base sh y.carried n o.signers A τ b.layout last x
  prepares : Prepares sh b y
  between : Between aes b.run x
  noise : b.layout.signers.val.testBit sh.me.val → y.y.length = n * 1280
  first : x.stage = .Joined → First sh n b.layout y
  told : x.stage ≠ .Joined → cutAt y.carried ≤ x.done → Told b.layout x
def Inv (aes : Cipher) (sh : key.Share) (k : keys.Keys) (o : order.Order) (B : Running) : Prop :=
  Either k ∧ ∃ b y x n, B = .Attempts b ∧ Holds aes sh o b y x n

variable (W : Words64) (A : Aes inferInstance aes) (L : Batch.Aligns inferInstance) {sh k o b y x n} (hk : Either k) (h : Holds aes sh o b y x n)
include W A L hk h
theorem round_goes (reply : Slice U8) (wet : ¬ Dry aes k b.run reply (Turned sh (.Attempts b))) :
    ∃ a, Attempts.round sh b.layout y b.run k reply = ok (some a) ∧ ∀ v, a = .ok v → ∀ b' : attempts.Batch, b'.run = v.2.1 → b'.layout = b.layout →
      Prepares sh b' v.2.2 → ∃ x', Holds aes sh o b' v.2.2 x' n := by
  obtain ⟨A', τ, last, B⟩ := h.base
  obtain ⟨u, s, e, m⟩ := take_ok W A L hk h.between reply fun d => wet (.inl ⟨x, h.between.runs, d⟩)
  cases u with
  | Err c => exact ⟨.error c, by simp [Attempts.round, e]; rfl, fun _ e => by cases e⟩
  | Ok _ =>
  obtain ⟨z, S, e1, e2, mo, d⟩ := m rfl
  have one : 1 ≤ cutAt y.carried := by unfold cutAt; split <;> omega
  obtain ⟨c | y', s', z', e3, S', la, q⟩ := work_goes S (B.move e1 e2) (fun t => h.first (d.resolve_right fun g => by omega).1) h.noise
    (by rw [h.prepares.core.2, State.count, B.count]) fun t a ma u mu => by
      obtain g | g := d
      · omega
      · exact mo _ (h.told (by simp [g.1]) (by omega) a ma u mu)
  · exact ⟨.error c, by simp [Attempts.round, e, e3]; rfl, fun _ e => by cases e⟩
  obtain ⟨q1, q2, q3⟩ := q y' rfl
  obtain ⟨u, t, e4, m⟩ := send_ok W A L hk S' fun d => wet (.inr ⟨s, s', z', e, ⟨y, y', h.prepares, e3⟩, S'.runs, d⟩)
  cases u with
  | Err c => exact ⟨.error c, by simp [Attempts.round, e, e3, e4]; rfl, fun _ e => by cases e⟩
  | Ok out =>
  obtain ⟨x', Bt, g1, g2, g3, g4, g5⟩ := m out rfl
  refine ⟨.ok (out, t, y'), by simp [Attempts.round, e, e3, e4]; rfl, ?_⟩
  rintro _ ⟨⟩ b' r l P
  refine ⟨x', q1 ▸ h.order, ⟨A', τ, last, l ▸ q1 ▸ ((B.move e1 e2).later la).move g1 g2⟩, P, r ▸ Bt, l ▸ q2 ▸ h.noise,
    fun s => by rcases g4 with g | g <;> simp [g] at s, fun _ c a ma u mu => g5 _ (q3 ?_ a (l ▸ ma) u mu)⟩
  rwa [q1, g3, la.done] at c
theorem hands (reply : Slice U8) (wet : ¬ Dry aes k b.run reply (Turned sh (.Attempts b))) :
    Hands aes k b.run reply fun r₁ r₂ => ∃ y', Attempts.work sh b.layout y r₁ = some (.ok y', r₂) := by
  obtain ⟨A', τ, last, B⟩ := h.base
  refine hands_ok W A L hk h.between reply wet fun s z S ⟨e1, e2, mo, d⟩ _ ⟨_, e⟩ => ?_
  have one : 1 ≤ cutAt y.carried := by unfold cutAt; split <;> omega
  refine (work_goes S (B.move e1 e2) (fun t => h.first (d.resolve_right fun g => by omega).1) h.noise
    (by rw [h.prepares.core.2, State.count, B.count]) fun t a ma u mu => ?_).engaged e
  obtain g | g := d
  · omega
  · exact mo _ (h.told (by simp [g.1]) (by omega) a ma u mu)
omit A L hk in
theorem pass_goes (reply : Slice U8) : ∃ a, pass (Attempts.made sh b.layout y) b.run reply = ok (some a) ∧ ∀ v, a = .ok v → v.1 = b.run.g := by
  obtain ⟨A', τ, last, B⟩ := h.base
  obtain ⟨a, e, g⟩ := pass_ok W h.between reply (Q := fun _ => True) fun s z P _ e1 e2 _ e4 =>
    made_finds P (B.move e1 e2) (by rw [e1, e4]; exact reached_short W h.between.reached) h.noise
  exact ⟨a, e, fun v ev => (g v ev).1⟩
end Att

theorem plansAttempts : PlansAttempts := plansAttempts'
/-- What the places of an admitted order for attempts hold. -/
theorem brought {P : party.Party} {b s q o τ all} {at' : Slice Usize} (F : FitParty P) (e : admitted P b = .ok (s, q, o, nats at'.val))
    (t : o.task = .Attempts τ all) : let (p, items) := (P.share.group.profile, at'.val.filterMap fun i => P.pool.items.val[i.val]?.map (·.item))
    Attempts.Sized p all.deref ∧ (∀ i ∈ at'.val, i.val < P.pool.items.val.length) ∧ at'.val.length < 2 ^ 16 ∧
    (∃ blocks, List.Forall₂ (Attempts.IsBlock (NunatakCores.deg p.cores)) (Attempts.blocksIn items) blocks ∧ (∀ y ∈ blocks, Attempts.Whole p y) ∧
      blocks.length = (carries (lists all.val)).count true) ∧
    (o.signers.val.testBit P.share.me.val → (Attempts.sharesIn items).length = all.val.length) ∧
    ∀ a ∈ Attempts.sharesIn items, a.length = 1280 ∧ ∀ x ∈ a, x < 2 ^ 17 := by
  obtain ⟨od, -, ad, -⟩ := Model.admitted_ok e
  have hp := F.share.group.row
  have nm : named o = partsOf all.val := by simp [named, t]
  have sz : Attempts.Sized P.share.group.profile all.deref := by
    have := od.count.2
    refine ⟨by simpa [t, countOf, kindOf] using this, fun a m => ?_⟩
    simpa using (od.parts (a.val.map (·.map nameId)) (by rw [nm]; exact List.mem_map_of_mem (by simpa using m))).1
  obtain ⟨i1, i2, i3⟩ := Att.held_items F.pool ad
  obtain ⟨k1, k2, k3, k4⟩ := Att.kinds i3
  obtain ⟨c1, c2⟩ := Att.owed_counts (S := o.signers.val) (j := P.share.me.val) all.val fun a m => (od.parts a (nm ▸ m)).2
  rw [← nm] at c1 c2
  obtain ⟨blocks, b1, b2⟩ := Att.wholes hp k3
  have ll := (Proof.Att.carries_at sz).1
  have few := sz.1
  simp only [deref_val] at ll few
  refine ⟨sz, i1, ?_, ⟨blocks, b1, b2, b1.length_eq.symm.trans (k1.trans c1)⟩, fun g => by rw [k2, c2, if_pos g], k4⟩
  have := Nat.mul_le_mul few hp.stages.2
  have := List.count_le_length (a := true) (l := carries (lists all.val))
  have := List.length_eq_countP_add_countP (l := owed (named o) o.signers.val P.share.me.val) (p := (·.2 = 0))
  simp only [decide_not, decide_eq_true_eq, ne_eq] at this c1
  rw [i2, this, c1, c2]; split <;> omega
theorem attemptsKind : Kind 0 := fun W aes A L => by
  refine ⟨Att.Inv aes, ?_, ?_, ?_⟩
  · intro P b s q o places at' fresh F e kind ea
    obtain ⟨τ, all, t⟩ : ∃ τ all, o.task = .Attempts τ all := by cases c : o.task <;> simp_all [kindOf]
    have hp := F.share.group.row
    subst ea
    obtain ⟨sz, i1, short, ⟨blocks, b1, b2, lb⟩, k2, k4⟩ := brought F e t
    obtain ⟨l, el, pl⟩ := spec_imp_exists (attempts_plan W o.signers q.preparers τ.val hp F.keys.1.fit.valid sz)
    have St := attemptsStarts_holds W P.share P.keys P.noise P.limits s q o.signers τ all.deref P.pool.items.deref at' fresh blocks l
    simp only [deref_val] at St pl el
    replace St := St F.share F.keys.1.fit.valid F.noise sz i1 short b1 b2 lb (fun g => by rw [if_pos g, k2 g])
      (fun a m => by split at m; exacts [k4 a m, by simp at m]) el
    rw [begin, t]
    dsimp only
    rcases l with ⟨La, Pl⟩ | why
    swap
    · obtain ⟨r, er, rfl⟩ := spec_imp_exists St
      exact ⟨_, by rw [er]; exact map_ok' _ _, fun _ e => by cases e⟩
    obtain ⟨-, R, Fl, -, last, lay⟩ := pl
    obtain ⟨a, ea, st⟩ := start_ok (aes := aes) W F.keys.1 R Fl s q (Att.body_short e) lay.parties.2
    obtain ⟨r, er, g⟩ := spec_imp_exists (St (fun x m w mw => by
      obtain ⟨lt, ex⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 m)
      exact lb ▸ ((lay.slots _ lt).carried w (ex ▸ mw)).1.1) a ea)
    refine ⟨_, by rw [er]; exact map_ok' _ _, fun z ez => ?_⟩
    rcases r with ⟨B, out⟩ | _ <;> cases ez
    rcases a with ⟨run, out'⟩ | _
    swap; · exact g.elim
    obtain ⟨-, g1, g2, g3⟩ := g
    obtain ⟨x, Bt, e1, e2, e3, e4⟩ := st _ rfl
    have sg : B.layout.signers = o.signers := g2 ▸ lay.shaped.2.1
    have bl := Proof.Att.block_facts hp
    refine ⟨F.keys.1, B, _, x, all.val.length, rfl, ⟨τ, all, t, sz, rfl⟩, ⟨_, _, last, F.share, g2 ▸ e1 ▸ lay, e2.trans (by rw [F.keys.2.1.2.2.2.1])⟩, g3,
      g1 ▸ Bt, fun c => ?_, fun _ => ⟨fun s hs v mv => ?_, fun c => ?_⟩, fun c => absurd e3 c⟩
    · rw [sg] at c
      simp only [Attempts.atJoin, if_pos c]
      rw [List.flatten_eq_flatMap, Proof.Att.blocks_length id (n := 1280) _ fun v mv => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mv; simp [noiseY]]
      simp [k2 c]
    · simp only [Attempts.atJoin] at mv ⊢
      rw [getElem!_pos _ s (by simpa using hs), List.getElem_map] at mv
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 mv
      have hi := List.mem_range.1 hi
      rw [Proof.Att.blocks_length (n := NunatakCores.placesIn P.share.group.profile.cores 1 s) _ _ fun z mz => ?_, lb]
      obtain ⟨-, w2, w3⟩ := b2 z mz
      have lt : i < z.bits.length := by rw [w2]; split at hi <;> omega
      rw [NunatakCores.Prep.toSlot_length, getElem!_pos z.bits i lt, w3 _ (List.getElem_mem lt), Nat.div_self (by omega), List.getElem_range]
      exact Nat.one_mul _
    · rw [sg] at c
      simp only [Attempts.atJoin, if_pos c]
      rw [Proof.Att.blocks_length (n := 1536) _ _ fun v _ => by simp [noiseLow]]
      simp [k2 c]
  · rintro sh k o _ reply ⟨hk, b, y, x, n, rfl, h⟩
    obtain ⟨a, ea, dg⟩ := Att.pass_goes W h reply
    obtain ⟨_, _, _, B⟩ := h.base
    obtain ⟨τ, names, t, sz, ec⟩ := h.order
    refine ⟨h.between.engaged, ⟨y, h.prepares, fun wet => ⟨(Att.round_goes W A L hk h reply wet).imp fun _ g => g.1,
      Att.hands W A L hk h reply wet⟩, a, ea⟩, fun made em => ⟨?_, ?_⟩⟩
    · obtain ⟨r, er, g⟩ := spec_imp_exists (Proof.Att.leaves W sh b y reply o τ names a B.share h.prepares t B.lays.shaped.2.1.symm sz ec ea)
      exact g made (Result.ok_injective (er.symm.trans em))
    · obtain ⟨r, er, g⟩ := spec_imp_exists ((attemptsSteps_holds W sh b y reply B.share h.prepares).2.2 a ea)
      obtain rfl := Result.ok_injective (er.symm.trans em)
      cases a with
      | error _ => exact g.elim
      | ok v => exact g.1.trans (dg v rfl)
  · rintro P o _ reply out B' ⟨hk, b, y, x, n, rfl, h⟩ wet e
    obtain ⟨a, ea, nx⟩ := Att.round_goes W A L hk h reply wet
    obtain ⟨_, _, _, B⟩ := h.base
    obtain ⟨⟨r, b'⟩, er, g⟩ := spec_imp_exists ((attemptsSteps_holds W P.share b y reply B.share h.prepares).2.1 _ a ea)
    rw [stepOf, er, map_ok'] at e
    cases Result.ok_injective e
    cases a with
    | error _ => exact g.elim
    | ok v =>
      obtain ⟨x', h'⟩ := nx v rfl b' g.2.1 g.2.2.1 g.2.2.2
      exact ⟨hk, b', _, x', n, rfl, h'⟩

end Refine.Serac.Proof.Joined
