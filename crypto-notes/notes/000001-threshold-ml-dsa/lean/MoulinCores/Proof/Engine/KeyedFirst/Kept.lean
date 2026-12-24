import MoulinCores.Proof.Engine.KeyedFirst.KeptPass

/-! # First kind on keys: steps after the message, and the invariant -/
noncomputable section
namespace MoulinCores.Run.First.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open MoulinCores.Wire.First (Label Lot look)
open Frame.Supply (Port Post moves)
open Enters Follow
open First.Swap (hosting barePorts conv common_eq conv_port)
open First.Stack (move)
open Run.Keyed (Below)
open Run.Stack (Firm)
open SeedEngine.Keyed.Proof (Ends.map' Ends.map Ends.triv Ends.and)
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} {X : F.Rules C C'}
  (L : Later K) {B : Type} {RB : B → Type} (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) {Z : K.setup.Simulator B RB} (w : K.Lots Z)
  (ν : Vec 5 Short → PMF Pair) (N : Counts) (key : Key) {u : St Z} {f f' : Below X}
attribute [local instance] anyDraws
open AfterMessage

variable {panel L opens w ν N key}
theorem Kitted.set {Bk Bk' : Book p} {g} (h : Kitted Bk g) {j a x} (e : Bk'.phase = (Bk.setPhase j a x).phase) (r : Bk'.requests = Bk.requests)
    (hx : ∀ s v, x = some (s, v) → if s = .after p.last ∨ s = .releasing then ∃ r, Bk.requests[a.1]? = some r ∧ g (r.nonce a.2).1 = some v.kit.1 else v.kit = 0) :
    Kitted Bk' g := by
  intro l b s v z
  rw [e, phase_set] at z
  rw [r]
  by_cases y : l = j ∧ b = a
  · rw [if_pos y] at z; exact y.2 ▸ hx s v z
  · rw [if_neg y] at z; exact h l b s v z
theorem kitted_effect (Bk : Book p) (g) (c : Chal) (x : MoulinCores.Call p) (h : Kitted Bk g)
    (hx : ∀ n i j κ v r, x = .act n (.open i j κ) → Bk.phase j (n, i) = some (.before p.last, v) → Bk.requests[n]? = some r → g (r.nonce i).1 = some κ.1) :
    Kitted (effect C Bk c x).2 g := by
  rcases x with _ | _ | ⟨n, x⟩ | ⟨l, y⟩ | l
  · exact h
  · exact h
  · simp only [effect]
    rcases Bk.key with _ | k
    · exact h
    rcases hr : Bk.requests[n]? with _ | r
    · exact h
    dsimp only
    cases x <;> simp only [acted] <;> try exact h
    case top i l msg => split_ifs <;> first | exact h | exact h.set rfl rfl (by rintro _ _ ⟨⟩; simp)
    case hear i l w =>
      split
      · next v e => split_ifs; exacts [h.set rfl rfl (by rintro _ _ ⟨⟩; simpa using h _ _ _ _ e), h.set (x := none) rfl rfl nofun]
      · exact h
    case «open» i l κ =>
      split
      swap
      · exact h
      rename_i s v e
      by_cases w : (∀ b, p.stage b = s → Bk.held l (.block (r.blockAt n i b)) = some (.bound (n, i))) ∧ (s = p.last → Bk.Free l r.crew (.kit κ))
      swap
      · rw [if_neg w]; exact h
      rw [if_pos w]
      refine h.set (j := l) (a := (n, i)) rfl rfl ?_
      rintro _ _ ⟨⟩
      by_cases z : s = p.last
      · subst z; simp only [true_or, if_true]; exact ⟨r, hr, hx n i l κ v r rfl e hr⟩
      · simpa [z] using h _ _ _ _ e
    case tell i l ψ D =>
      split
      swap
      · exact h
      rename_i s v e
      have := h _ _ _ _ e
      dsimp only
      split_ifs with w₁ w₂ <;> refine h.set rfl rfl ?_
      · rintro _ _ ⟨⟩; simpa [w₂] using this
      · rintro _ _ ⟨⟩; simpa [w₂] using this
      · nofun
    case release i l =>
      split
      · split_ifs <;> first | exact h | exact h.set rfl rfl nofun
      · exact h
    case close i l => exact h.set rfl rfl nofun
  · simp only [effect]
    split <;> first | exact h | exact h.set rfl rfl nofun
  · intro j a s v z
    by_cases w : j = l
    · subst w; simp [effect] at z
    · exact h j a s v (by simpa [effect, w] using z)
/-- The sender of a message that is due, where it stands after the step, and the record of releases. -/
theorem note_effect (W : MoulinCores.Wire.First.Desk F.rings) (named pool) (Bk : Book p) (c : Chal) (x : MoulinCores.Call p) :
    let r := effect C Bk c x
    match (W.note named pool r.2 x r.1).2 with
    | none => r.2.releases = Bk.releases
    | some (j, l) => sender x = some j ∧ match l with
      | .top a _ => r.2.releases = Bk.releases ∧ ∃ v, r.2.phase j a = some (.topped, v)
      | .stage a s v => r.2.releases = Bk.releases ∧ r.2.phase j a = some (.after s, v)
      | .open a v => r.2.releases = update Bk.releases a (update (Bk.releases a) j (some v)) ∧ Bk.phase j a = some (.releasing, v)
      | .answer .. => False := by
  rcases x with _ | _ | ⟨n, x⟩ | ⟨l, y⟩ | l
  · exact rfl
  · exact rfl
  rotate_left
  · show (effect C Bk c (.drop l y)).2.releases = _
    simp only [effect]; split <;> rfl
  · exact rfl
  simp only [effect]
  rcases Bk.key with _ | k
  · cases x <;> exact rfl
  rcases Bk.requests[n]? with _ | r
  · cases x <;> exact rfl
  dsimp only
  cases x <;> simp only [acted] <;> try first | exact trivial | exact rfl
  case top i l msg =>
    split_ifs <;> first | exact rfl | exact ⟨rfl, rfl, _, (phase_set ..).trans (if_pos ⟨rfl, rfl⟩)⟩
  case hear i l w =>
    rcases Bk.phase l (n, i) with _ | ⟨_ | _ | _ | _ | _, v⟩ <;> try exact rfl
    by_cases z : Admitted c
    exacts [by dsimp only; rw [if_pos z]; exact rfl, by dsimp only; rw [if_neg z]; exact rfl]
  case «open» i l κ =>
    rcases Bk.phase l (n, i) with _ | ⟨_ | _ | s | _ | _, v⟩ <;> try exact rfl
    dsimp only
    by_cases w : (∀ b, p.stage b = s → Bk.held l (.block (r.blockAt n i b)) = some (.bound (n, i))) ∧ (s = p.last → Bk.Free l r.crew (.kit κ))
    swap
    · rw [if_neg w]; exact rfl
    rw [if_pos w]
    simp only [MoulinCores.Wire.First.Desk.note, Book.setPhase, update_self]
    exact ⟨rfl, rfl, trivial⟩
  case tell i l ψ D =>
    rcases Bk.phase l (n, i) with _ | ⟨_ | _ | _ | s | _, v⟩
    rotate_left 4
    · dsimp only
      by_cases z : ∀ y, p.stage (p.slot y) = s → p.Inside y (ψ y)
      exacts [by rw [if_pos z]; exact rfl, by rw [if_neg z]; exact rfl]
    all_goals exact rfl
  case release i l =>
    rcases e : Bk.phase l (n, i) with _ | ⟨_ | _ | _ | _ | _, v⟩ <;> try exact rfl
    dsimp only
    by_cases w : Bk.held l (.nonce (r.nonce i)) = some (.bound (n, i))
    · rw [if_pos w]
      simp only [MoulinCores.Wire.First.Desk.note, update_self, Option.map_some]
      exact ⟨rfl, trivial, e⟩
    · rw [if_neg w]; exact rfl

/-- The labels of Open and Answer. -/
def Opens : Label F.rings → Prop | .open .. | .answer .. => True | _ => False
theorem Bond.digest (h : Bond X u f) {j n} (e : u.1.base.desk.book.status j n = .passed) : digests u.1 j n ≠ none := by
  simpa [digests] using (h.passed j n).1 e
/-- A signer that owns the attempt, and from Open on the kit in the pool of its nonce, finds all that a message reads. -/
theorem Bond.due (h : Bond X u f) {req j} {l : Label F.rings} (keyed : j ∈ u.2.2.keyed) (hr : u.1.base.desk.book.requests[l.attempt.1]? = some req)
    (own : Core.Owns u.1.base.toFront j l.attempt .attempts)
    (stage : ∀ a s v, l = .stage a s v → if s = p.last then Core.Owns u.1.base.toFront j v.kit .kits else v.kit = 0)
    (kit : Opens l → Core.Owns u.1.base.toFront j l.kit .kits ∧ pooled u.1 (req.nonce l.attempt.2).1 = some l.kit.1)
    (opened : ∀ a v e, l = .answer a v e → u.2.2.opened a j = v) : Due Z u req j l := by
  have k := h.bound.choose_spec.1
  have at' := h.owned.attempt own hr
  have reqs : u.2.2.desk.book.requests = u.1.base.desk.book.requests := k.requests
  have late (z : Opens l) : j ∈ p.signers (((desk u.1.base.toFront u.1.more).program l.kit.1).map (·.2) |>.getD req.crew) := by
    obtain ⟨a, r, b, -⟩ := (kit z).1
    simp only [MoulinCores.Wire.First.Desk.program, desk, b, Option.map_some, Option.getD_some]
    exact (mem_sdiff.1 (h.owned.joined j _ r b (by rw [a]; nofun)).1).1
  refine ⟨(mem_sdiff.1 at'.1).2, keyed, ?_, reqs ▸ hr, ?_, fun n z => ?_, ⟨j, rfl, h.digest own.1, ?_⟩, fun z => ?_, opened, hr, fun z => ?_⟩
  · cases l
    exacts [(mem_sdiff.1 at'.1).1, (mem_sdiff.1 at'.1).1, late trivial, late trivial]
  · cases l <;> simp only [MoulinCores.Wire.First.Desk.crew, MoulinCores.Wire.First.Desk.program, desk, reqs]
  · obtain ⟨o, e⟩ : ∃ o, u.1.base.results j n = some o := by simpa [digests, Option.ne_none_iff_exists'] using z
    rw [show u.2.2.digest j n = _ from k.digest j n, got, digests, e]; rfl
  · rcases l with _ | ⟨a, s, v⟩ | _ | _
    · trivial
    · have := stage a s v rfl
      dsimp only
      split_ifs at this ⊢
      exacts [h.digest this.1, congrArg Prod.fst this]
    all_goals exact h.digest (kit trivial).1.1
  · obtain ⟨⟨a, r, b, -, c⟩, d⟩ := kit (by cases l <;> trivial)
    exact ⟨c.trans_le (h.listed b).choose_spec.2.2.2, h.digest a, h.digest at'.2.1, d, h.named j _ a⟩
  · obtain ⟨-, r, b, -⟩ := (kit (by cases l <;> trivial)).1
    exact fun y => by cases b.symm.trans y
/-- A change of the book that keeps requests and passes, with the notes `t` that differ in views and kept entries alone. -/
theorem Bond.book (h : Bond X u f) {s' : First.Home F C C'} {Bk : Book p} {tested opened kept} (k : Keeps u.1.base.desk.book Bk)
    (e : s'.base = { u.1.base with desk := { u.1.base.desk with book := Bk, tested := tested } }) (helped : s'.helped = u.1.helped)
    (e₁ : s'.more.helps = u.1.more.helps) (e₂ : s'.more.taken = u.1.more.taken) (e₃ : s'.more.named = u.1.more.named) (owned : Client.Owned C s'.base.toFront)
    (kits : Kitted Bk (pooled u.1)) (released : ∀ a j v, Bk.releases a j = some v → j ∈ u.2.2.keyed ∧ opened a j = v ∧
      ∃ r, Bk.requests[a.1]? = some r ∧ pooled u.1 (r.nonce a.2).1 = some v.kit.1) : Bond X (s', u.2.1, { u.2.2 with opened, kept }) f := by
  obtain ⟨base, more, _, helped'⟩ := s'
  dsimp only at e helped e₁ e₂ e₃
  subst e helped
  obtain ⟨b, t, hb⟩ := h.bound
  exact ⟨⟨b, t.same rfl rfl rfl rfl k.requests, e₁ ▸ hb⟩, owned, fun j n => (k.passed j n).trans (h.passed j n), h.helps.trans e₁.symm, h.taken.trans e₂.symm,
    e₂ ▸ h.helped, h.helper, e₃ ▸ h.marked, fun j n z => e₃ ▸ h.named j n ((k.passed j n).1 z),
    fun n o z => (h.pools n o z).mono (fun _ _ y => y) (fun _ _ y => k.requests ▸ y) (e₃ ▸ fun _ => id), kits, released, h.firm, h.keyed⟩
theorem kept_late (h : Bond X u f) (x) (ad : (desk u.1.base.toFront u.1.more).Admits N x) (hk : ∀ j, sender x = some j → j ∈ u.2.2.keyed) (c : Chal) :
    let b := booked x u.1 (effect C u.1.base.desk.book c x)
    Stays Z u (b.1, u.2) ∧ (∀ j l req, b.2 = some ((j, l), req) → Due Z (b.1, u.2) req j l ∧ ∀ m y, Bond X (keep b.1 j l m, u.2.1, u.2.2.sent j l y) f) ∧
      (b.2 = none → ∀ ch, Bond X ({ b.1 with more := { u.1.more with checked := ch } }, u.2) f) := by
  intro b
  have k := keeps_effect C u.1.base.desk.book c x
  have owned : Client.Owned C b.1.base.toFront := h.owned.effect c x rfl rfl
  have kits : Kitted (effect C u.1.base.desk.book c x).2 (pooled u.1) := by
    refine kitted_effect _ _ c x h.kits ?_
    rintro n i j κ v r rfl ph hr
    obtain ⟨-, r', x, a, -⟩ := (h.owned.attempt (h.owned.phase _ _ _ _ ph).1 hr).2
    obtain ⟨o, ho, prog, -⟩ := h.listed x
    obtain ⟨q, -, e, -⟩ := h.pools _ o ho (prog ▸ a)
    have e' : pooled u.1 (r.nonce i).1 = some q := by rw [pooled, show u.1.base.orders[_]? = _ from ho]; exact e
    rw [e', show κ.1 = (pooled u.1 (r.nonce i).1).getD _ from ad v r ph hr, e']; rfl
  have old {opened kept} (e : (effect C u.1.base.desk.book c x).2.releases = u.1.base.desk.book.releases) (e' : opened = u.2.2.opened) {s' : First.Home F C C'}
      (e₀ : s'.base = b.1.base) (e₁ : s'.helped = u.1.helped) (e₂ : s'.more.helps = u.1.more.helps) (e₃ : s'.more.taken = u.1.more.taken)
      (e₄ : s'.more.named = u.1.more.named) : Bond X (s', u.2.1, { u.2.2 with opened, kept }) f :=
    h.book k e₀ e₁ e₂ e₃ e₄ (e₀ ▸ owned) kits (e ▸ e' ▸ k.requests ▸ h.released)
  have cases := note_effect (C := C) (desk u.1.base.toFront u.1.more) (fun _ => {}) 0 u.1.base.desk.book c x
  refine ⟨{ (h.still h.bound).2.1 with requests := fun _ _ z => k.requests ▸ z }, fun j l req e => ?_, fun e ch => ?_⟩
  · obtain ⟨m, e, z₀⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, hr, z₁⟩ := Option.map_eq_some_iff.1 z₀
    cases z₁
    dsimp only at cases hr
    rw [e] at cases
    obtain ⟨sends, cases⟩ := cases
    rcases l with ⟨a, msg⟩ | ⟨a, s, v⟩ | ⟨a, v⟩ | _
    · obtain ⟨rel, v, ph⟩ := cases
      exact ⟨(old rel rfl rfl rfl rfl rfl rfl).due (hk j sends) hr (owned.phase _ _ _ _ ph).1 nofun False.elim nofun,
        fun _ _ => old rel rfl rfl rfl rfl rfl rfl⟩
    · refine ⟨(old cases.1 rfl rfl rfl rfl rfl rfl).due (hk j sends) hr (owned.phase _ _ _ _ cases.2).1 ?_ False.elim nofun,
        fun _ _ => old cases.1 rfl rfl rfl rfl rfl rfl⟩
      rintro _ _ _ ⟨⟩
      split_ifs with z
      · exact (owned.phase _ _ _ _ cases.2).2 (.inl (z ▸ rfl))
      · simpa [z] using kits _ _ _ _ cases.2
    · have rel (a' j') : (effect C u.1.base.desk.book c x).2.releases a' j' = if a' = a ∧ j' = j then some v else u.1.base.desk.book.releases a' j' := by
        rw [cases.1]
        by_cases y : a' = a
        · subst y; simp [update_apply]
        · simp [y]
      obtain ⟨r, hr', pool⟩ : ∃ r, u.1.base.desk.book.requests[a.1]? = some r ∧ pooled u.1 (r.nonce a.2).1 = some v.kit.1 := by simpa using h.kits _ _ _ _ cases.2
      obtain rfl : r = req := Option.some.inj (hr'.symm.trans (k.requests ▸ hr))
      have new : Bond X (b.1, u.2.1, { u.2.2 with opened := update u.2.2.opened a (update (u.2.2.opened a) j v) }) f := by
        refine h.book k rfl rfl rfl rfl rfl owned kits fun a' j' v' z => ?_
        rw [rel] at z
        split_ifs at z with y
        · obtain ⟨rfl, rfl⟩ := y
          cases z
          exact ⟨hk _ sends, by simp, r, hr, pool⟩
        · obtain ⟨x₁, x₂, x₃⟩ := h.released a' j' v' z
          refine ⟨x₁, Eq.trans ?_ x₂, k.requests ▸ x₃⟩
          by_cases y' : a' = a
          · subst y'; rw [update_self, update_of_ne fun z => y ⟨rfl, z⟩]
          · rw [update_of_ne y']
      have own := owned.releases a j v ((rel a j).trans (if_pos ⟨rfl, rfl⟩))
      have d := new.due (l := .open a v) (hk j sends) hr own.1 nofun (fun _ => ⟨own.2, pool⟩) nofun
      exact ⟨⟨d.honest, d.keyed, d.signer, d.request, d.crew, d.digest, d.titled, d.kit, nofun, d.listed, d.pool⟩, fun _ _ => new⟩
    · exact cases.elim
  · refine old ?_ rfl rfl rfl rfl rfl rfl
    dsimp only at cases
    rcases z : ((desk u.1.base.toFront u.1.more).note (fun _ => {}) 0 (effect C u.1.base.desk.book c x).2 x (effect C u.1.base.desk.book c x).1).2 with _ | ⟨j, l⟩ <;>
      rw [z] at cases
    · exact cases
    rcases l with _ | _ | ⟨a, v⟩ | _
    · exact cases.2.1
    · exact cases.2.1
    · obtain ⟨-, r, hr, -⟩ := (h.owned.phase _ _ _ _ cases.2.2).1
      simp only [b, booked, z, Option.bind_some, Label.attempt, k.requests, show u.1.base.desk.book.requests[a.1]? = _ from hr] at e
      cases e
    · exact cases.2.elim

theorem stepKept : StepKept := fun p F panel C C' K X L N ν B RB opens Z w key => by
  refine ⟨Bond X, fun f hf => ⟨⟨_, linked_start hf, nofun⟩, Client.owned_start, fun _ _ => by simp, rfl, rfl, fun _ _ => by simp, fun _ _ z => absurd rfl z, nofun,
      nofun, by simp, nofun, nofun, Run.Stack.firm_first w, nofun⟩,
    fun c u f hc h => kept_plain panel L opens w ν N key h c hc, fun j m u f h => kept_collect h j m, fun x u f hx ad hk h => ?_, fun a j e v r u f h hv hr => ?_,
    fun j y c u f h _ d => kept_deposit h d, fun u f j n h => h.alone, ?_, ?_, fun u f n n' rid h => h.bound.choose_spec.1.names,
    fun u f n x h e => ⟨(h.marked n x e).1, h.knows (h.marked n x e).2⟩, fun u f j n h e => ?_⟩
  · rw [via_step C N call _ (fun _ => rfl) (fun _ => rfl) hx]
    exact Ends.map _ fun c => kept_late h x ad hk c
  · obtain ⟨keyed, opened, r', hr', pool⟩ := h.released a j v hv
    cases hr.symm.trans hr'
    have own := h.owned.releases a j v hv
    exact ⟨h.due keyed hr own.1 nofun (fun _ => ⟨own.2, pool⟩) (by rintro _ _ _ ⟨⟩; exact opened),
      fun _ => h.book (.refl _) rfl rfl rfl rfl rfl h.owned h.kits h.released⟩
  · rintro u f n _ _ h ⟨j, o, a, rfl⟩ ⟨j', o', a', rfl⟩
    exact h.bound.choose_spec.1.agree a a'
  · rintro u f n n' _ h ⟨j, o, a, rfl⟩ ⟨j', o', a', e⟩
    exact h.bound.choose_spec.1.apart a a' e.symm
  · obtain ⟨o, e⟩ := Option.ne_none_iff_exists'.1 e
    obtain ⟨x, a, -⟩ := h.bound.choose_spec.1.results j n o e
    exact h.knows (by rw [show _ = some x from a]; nofun)

end MoulinCores.Run.First.Keyed
