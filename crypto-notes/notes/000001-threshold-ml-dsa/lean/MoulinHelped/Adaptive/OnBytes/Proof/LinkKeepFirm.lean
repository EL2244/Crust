-- Counterpart under static corruption: `MoulinHelped.Proof.LinkKeepFirm`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepGrow
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepPlan
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
attribute [local instance] noBad
variable {G : Setup} {k : Kit G} {g : Fix'} {s s' : Wires G} {σ σ' : Mach G}

theorem Follows.call {O Q β : Type} {R : Q → Type} {ok call call' ans fin} {p : PartySteps G O Q R β} {past live}
    (h : Follows ok call ans fin p past live) (u : ∀ x, call x → call' x) : Follows ok call' ans fin p past live := by
  induction p generalizing past live with
  | done b => exact h
  | fail => trivial
  | send m f ih => exact ⟨h.1, fun r l => ih r l (h.2 r l)⟩
  | ask x f ih => exact ⟨u x h.1, fun y a => ih y (h.2 y a)⟩
theorem Firm.first_lt (F : Firm k g s σ) {o} (m : o ∈ origins s) : o.first < (wd σ).runs.length := by
  obtain ⟨a, e, -⟩ := (F.made o m).1.run; exact (List.getElem?_eq_some_iff.1 e).1
theorem chain_one {t p nb rid y r} (c : Chain g s σ t p nb rid y 1 0 0 [r]) :
    ∀ j ∈ t.partyList ++ t.receiverList, ∃ b, Names s σ j b (r.nonces j) := by
  generalize e1 : 1 = n at c; generalize e2 : [r] = past at c; generalize e3 : 0 = tr at c
  intro j m
  cases c with
  | base => cases e1
  | pass => cases e1
  | view i live taken cs common nonces a b c d =>
    obtain rfl : _ = 0 := (Nat.succ.inj e1).symm
    obtain ⟨rfl, -⟩ := List.cons.inj e2
    have := ((if_pos rfl).mp d).2 j; rw [if_pos m] at this; exact ⟨_, by rw [marked_nonces]; exact this⟩
  | wave ts msg a b b' c =>
    exfalso; have : ts.tail.length = 0 := e3.symm; exact c (List.length_eq_zero_iff.1 this)
theorem mem_others {l : Link G} {j} (m : j ∈ others l) : j ∈ l.task.partyList ++ l.task.receiverList := List.mem_of_mem_erase m
variable (F : Firm k g s σ) (h : Grows s σ s' σ')
include F h
theorem EdgeOk.mono {e} (u : EdgeOk k s σ e) : EdgeOk k s' σ' e := by
  obtain ⟨o, m, j, m', a, b, y, ct, d1, d2, d3, d4, d5, d6⟩ := u
  exact ⟨o, h.origins m, j, m', get_of_prefix h.kems a, h.replied _ (F.first_lt m) b, y, ct, d1.mono h, d2, d3, d4,
    fun a e => get_of_prefix h.cts (d5 a e), fun e => h.tried (d6 e)⟩
omit F in
theorem Ready.mono {l r} (u : Ready g s σ l r) : Ready g s' σ' l r := by
  obtain ⟨nb, y, c⟩ := u.chain
  refine ⟨h.origins u.origin, u.inherits.mono h, ⟨u.keys.1, fun j m => ?_⟩, ⟨nb, y, c.mono h⟩, u.own⟩
  rcases u.keys.2 j m with this | this
  · exact .inl (this.mono h)
  · obtain ⟨c', a1, a2, a3, a5, a4⟩ := this
    refine .inr ⟨c', pairOf_mono h a1, a2.mono h, fun p => (a3 p).mono h fun b mb e => ?_, a5,
      fun p => (a4 p).imp fun _ x => ⟨runOf_mono h x.1, h.made x.2⟩⟩
    obtain ⟨z, ⟨o, mo, -, -, e'⟩ | ⟨e', -⟩⟩ := chain_one c j (mem_others m)
    · exact (h.fresh b mb).elim id fun n => (n.2 o mo (Sum.inl.inj (e'.symm.trans e))).elim
    · rw [e] at e'; cases e'
omit F in
theorem FirstOk.mono {y} (u : FirstOk g s σ y) : FirstOk g s' σ' y := by
  obtain ⟨a, b, ⟨r, c, d⟩, x, e, f⟩ := u
  obtain ⟨x', e', -, -, f'⟩ := h.runs _ x e
  exact ⟨a, h.replied _ (List.getElem?_eq_some_iff.1 e).1 b, ⟨r, c, d.mono h⟩, x', e', f' _ f⟩
omit h in
theorem Snap.hidden {l j} (u : Snap σ l) (m : j ∈ others l) (c : j ∉ fl σ) : ∃ x, pairOf (sh σ) l j = some (.inl x) := by
  obtain ⟨y, my, -, e, -, e', -, -, tn⟩ := u
  obtain ⟨-, -, ⟨r, -, d⟩, -⟩ := F.firsts.1 y my
  have := (d.keys.2 j (tn.others (congrArg (·.party) e) m)).resolve_left fun u => c u.1
  obtain ⟨x, a, -⟩ := this; exact ⟨x, by unfold pairOf at *; rw [← e']; exact a⟩
theorem Agreed.mono {l} (v : Snap σ l) (u : Agreed σ l) : Agreed σ' l := fun j m c => by
  replace c : j ∉ fl σ := fun u => c (h.fallen u)
  obtain ⟨y, my, a, b, e⟩ := u j m c; obtain ⟨x, p⟩ := v.hidden F m c
  exact ⟨y, h.firsts my, a, b, (pairOf_mono h p).trans (pairOf_mono h (e ▸ p)).symm⟩
omit F in
theorem tagsAt_mono {d} : tagsAt σ d ⊆ tagsAt σ' d := by unfold tagsAt; split_ifs; exacts [h.early, h.late]
omit F in
theorem TagOk.mono {x} (u : TagOk g s σ x) : TagOk g s' σ' x := by
  obtain ⟨l, d, f, j, y, e, a1, a2, a3, a4, a5, a6, a7, a8⟩ := u
  exact ⟨l, d, f, j, y, e, a1.mono h, a2.mono h, a3, a4, a5, pairOf_mono h a6, tagsAt_mono h a7, a8⟩
theorem RecOk.mono {x} (u : RecOk g s σ x) : RecOk g s' σ' x := by
  obtain ⟨l, d, a1, a2, a3, a4, a5, a6, a7⟩ := u
  exact ⟨l, d, a1.mono h, a2.mono h, a3.mono F h a1, a4, a5, a6, a7.mono h⟩
omit F in
theorem WaitsLate.mono {l a} (u : WaitsLate (wd σ) l a) : WaitsLate (wd σ') l a := by
  obtain ⟨m, f, live, a1, a2, a3, a4, a5⟩ := u
  exact ⟨m, f, live, a1, a2, a3, a4, Follows.call (p := .send m f) a5 fun x c => by cases x <;> first | trivial | exact Numbers.mono h c⟩
theorem Rides.mono {l} (u : Rides g s σ l)
    (early : ∀ e, l.runBelow = .inl e → l.isOpen → (wd σ').runs[e]? = (wd σ).runs[e]? ∧ σ'.2.seconds.lookup e = σ.2.seconds.lookup e)
    (late : ∀ e, l.runBelow = .inr e → (lt σ').runs[e]? = (lt σ).runs[e]?)
    (waits : ∀ e, l.runBelow = .inr e → (lt σ').fast.waits.lookup e = (lt σ).fast.waits.lookup e := by exact fun _ _ => rfl)
    (wides : ∀ e, l.runBelow = .inl e → l.isOpen → σ'.2.wides.lookup e = σ.2.wides.lookup e := by exact fun _ _ _ => rfl)
    (still : fl σ' = fl σ := by exact rfl) : Rides g s' σ' l := by
  refine ⟨still ▸ u.1, ?_⟩; replace u := u.2
  rcases e : l.runBelow with e' | e' <;> rw [e] at u <;> dsimp only [Sum.elim] at u ⊢
  · refine ⟨u.1, u.2.1, fun o => ?_⟩
    obtain ⟨a, m, b1, b2, b3, b4, b5, b6⟩ := u.2.2 o; obtain ⟨c1, c2⟩ := early e' e o
    exact ⟨a, c1 ▸ m, b1, b2, fun n => ⟨(b3 n).1.mono h, (b3 n).2⟩, fun n => ⟨(b4 n).1.mono h, (b4 n).2.mono h⟩,
      fun n z => (b5 n z).mono F h (b4 (by omega)).1, c2 ▸ wides e' e o ▸ b6⟩
  · obtain ⟨a, m, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := u
    refine ⟨a, late e' e ▸ m, b1, b2.mono h, b3.mono h, b4.mono F h b2, b5, b6, still ▸ b7, b8, fun o => ?_⟩
    have := b9 o; split_ifs at this ⊢
    exacts [⟨⟨by unfold Waiting at *; rw [waits e' e]; exact this.1.1, this.1.2⟩, this.2⟩, this.mono h]
theorem Firm.grow (calm : Calm σ')
    (hashes : ∀ x ∈ (lg σ').hashes, x ∈ (lg σ).hashes ∨ x.2 = List.ofFn (n := 64) (g (.inr (.pub (.hash x.1)))) := by exact fun _ m => .inl m)
    (rosters : s'.committees = s.committees ∧ s'.barred = s.barred ∨ ∀ x ∈ s'.committees, Hashed σ' "cohort" [x.2.1] x.2.2 ∧
      x.2.1.length < 2 ^ 100 ∧ x.2.2 ∉ s'.barred ∧ ∀ x' ∈ s'.committees, x.2.1 = x'.2.1 → x.1 = x'.1 := by exact .inl ⟨rfl, rfl⟩)
    (made : ∀ l ∈ origins s', l ∈ origins s ∨ Made k s' σ' l ∧ ∀ l' ∈ origins s', l' = l ∨ l'.first ≠ l.first ∧ Unlike l l' ∧ Unlike l' l :=
      by exact fun _ m => .inl m)
    (kems : (sh σ').kems = (sh σ).kems ∨ ∀ (n n' a : ℕ), (sh σ').kems[n]? = some (.inl a) → (sh σ').kems[n']? = some (.inl a) →
      n = n' ∧ a < (sh σ').cts.length := by exact .inl rfl)
    (edges : (sh σ').edges = (sh σ).edges ∨ (((sh σ').edges.map (·.1.1)).Nodup ∧ ∀ e ∈ (sh σ').edges, e ∈ (sh σ).edges ∨ EdgeOk k s' σ' e) ∧
      ∀ a x c y, ((a, x), .inl c, y) ∈ (sh σ').edges → ((c, y), .inl a, x) ∉ (sh σ').edges := by exact .inl rfl)
    (opened : ∀ x ∈ (lg σ').opened, x ∈ (lg σ).opened ∨ OpenOk s' σ' x := by exact fun _ m => .inl m)
    (names : (sh σ').made = (sh σ).made ∧ σ'.2.seeded = σ.2.seeded ∨ (∀ x ∈ (sh σ').made, x.2 < (sh σ').names.length ∧
      x.2 ∉ σ'.2.seeded ∧ ∀ x' ∈ (sh σ').made, x.1 = x'.1 ↔ x.2 = x'.2) ∧ ∀ c ∈ σ'.2.seeded, c < (sh σ').names.length := by exact .inl ⟨rfl, rfl⟩)
    (firsts : ∀ y ∈ σ'.2.firsts, y ∈ σ.2.firsts ∨ FirstOk g s' σ' y ∧ ∀ y' ∈ σ'.2.firsts, y'.1 = y.1 → y' = y := by exact fun _ m => .inl m)
    (seconds : ∀ y ∈ σ'.2.seconds, y ∈ σ.2.seconds ∨ y.1 < (wd σ').runs.length := by exact fun _ m => .inl m)
    (tagged : ∀ x ∈ (sh σ').tagged, x ∈ (sh σ).tagged ∨ TagOk g s' σ' x := by exact fun _ m => .inl m)
    (recs : ∀ x ∈ s'.stored, x ∈ s.stored ∨ RecOk g s' σ' x ∧ ∀ x' ∈ s'.stored, x.2.1 = x'.2.1 → x.2.2.1.runNo = x'.2.2.1.runNo ∧ x.2.2.1.keyNo = x'.2.2.1.keyNo :=
      by exact fun _ m => .inl m)
    (zero : (wd σ').committed = (wd σ).committed ∨ ∀ y ∈ (wd σ').committed, y.2 = 0 := by exact .inl rfl)
    (places : s'.links = s.links ∨ ∀ (c c' : ℕ) (l l' : Link G), s'.links[c]? = some l → s'.links[c']? = some l' → l.runBelow = l'.runBelow → c = c' :=
      by exact .inl rfl)
    (pads : ∀ y ∈ σ'.2.pads, y ∈ σ.2.pads ∨ Snap σ' y.1 ∧ Digests g s' σ' y.1 y.2 ∧ Agreed σ' y.1 ∧ y.1.attempts ≠ 0 ∧ y.1.task.slots = 0 :=
      by exact fun _ m => .inl m)
    (brief : s'.links = s.links ∨ ∀ l ∈ s'.links, Brief l := by exact .inl rfl)
    (seals : ∀ l ∈ σ'.2.seals, l ∈ σ.2.seals ∨ SealOk σ' l := by exact fun _ m => .inl m)
    (fell : Quiet s σ s' σ' ∨ Fell k s' σ' := by exact .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ m => m⟩)
    (sealed : ∀ L₀ ∈ σ'.2.seals, L₀ ∈ σ.2.seals ∨ ∃ y ∈ σ'.2.firsts, y.1 = L₀.first := by exact fun _ m => .inl m) : Firm k g s' σ' where
  calm := calm
  hashes x m := (hashes x m).elim (F.hashes x) id
  rosters := rosters.elim (fun e x m => by
    rw [e.1] at m; rw [e.1, e.2]; have := F.rosters x m; exact ⟨this.1.mono h, this.2⟩) id
  made l m := (made l m).elim (fun o => ⟨(F.made l o).1.mono h, fun l' m' => (made l' m').elim ((F.made l o).2 l') fun n => by
      rcases n.2 l m with rfl | n
      · rw [if_pos rfl]
      · rw [if_neg n.1]; exact n.2.2⟩)
    fun n => ⟨n.1, fun l' m' => by
      rcases n.2 l' m' with rfl | n
      · rw [if_pos rfl]
      · rw [if_neg (Ne.symm n.1)]; exact n.2.1⟩
  kems := kems.elim (fun e n n' a x y => by
    rw [e] at x y; exact ⟨(F.kems n n' a x y).1, (F.kems n n' a x y).2.trans_le h.cts.length_le⟩) id
  edges := edges.elim (fun e => by rw [e]; exact ⟨F.edges.1, fun x m => (F.edges.2 x m).mono F h⟩)
    fun e => ⟨e.1.1, fun x m => (e.1.2 x m).elim (fun o => (F.edges.2 x o).mono F h) id⟩
  once := edges.elim (fun e => e ▸ F.once) (·.2)
  opened x m := (opened x m).elim (fun o => (F.opened x o).mono h) id
  names := names.elim (fun e => by
    rw [e.1, e.2]
    exact ⟨fun x m => ⟨(F.names.1 x m).1.trans_le h.names.length_le, (F.names.1 x m).2⟩, fun c m => (F.names.2 c m).trans_le h.names.length_le⟩) id
  firsts := ⟨fun y m => (firsts y m).elim (fun o => (F.firsts.1 y o).mono h) (·.1), fun y m y' m' e =>
    (firsts y m).elim (fun o => (firsts y' m').elim (fun o' => F.firsts.2 y o y' o' e) fun n => n.2 y m e) fun n => (n.2 y' m' e.symm).symm⟩
  seconds y m := (seconds y m).elim (fun o => (F.seconds y o).trans_le h.length) id
  tagged x m := (tagged x m).elim (fun o => (F.tagged x o).mono h) id
  recs x m := (recs x m).elim (fun o => ⟨(F.recs x o).1.mono F h, fun x' m' e => (recs x' m').elim (fun o' => (F.recs x o).2 x' o' e)
    fun n => (n.2 x m e.symm).imp Eq.symm Eq.symm⟩) id
  zero := zero.elim (fun e => e ▸ F.zero) id
  places := places.elim (fun e => e ▸ F.places) id
  pads y m := (pads y m).elim (fun o => let u := F.pads y o; ⟨u.1.mono h, u.2.1.mono h, u.2.2.1.mono F h u.1, u.2.2.2⟩) id
  brief := brief.elim (fun e => e ▸ F.brief) id
  fell := fell.elim (F.fell.keep h) id
  seals l m := (seals l m).elim (fun o => let ⟨a, ⟨y, b, c⟩, S, z⟩ := F.seals l o; ⟨a, ⟨y, b, c.mono h⟩, S.mono h, z⟩) id
  sealed L m := (sealed L m).elim (fun o => let ⟨y, my, e⟩ := F.sealed L o; ⟨y, h.firsts my, e⟩) id
omit h in
theorem Firm.brief_set {c : ℕ} {L : Link G} (u : Brief L) : ∀ l ∈ s.links.set c L, Brief l :=
  fun l m => (List.mem_or_eq_of_mem_set m).elim (F.brief l) fun e => e ▸ u
omit h in
theorem Firm.brief_append {L : Link G} (u : Brief L) : ∀ l ∈ s.links ++ [L], Brief l :=
  fun l m => (List.mem_append.1 m).elim (F.brief l) fun e => List.mem_singleton.1 e ▸ u
end MoulinHelped.Adaptive.OnBytes.Linking.Keep
