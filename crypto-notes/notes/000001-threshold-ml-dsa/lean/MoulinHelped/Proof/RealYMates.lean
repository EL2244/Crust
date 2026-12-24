import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinHelped.Model.Bytes.Further
import MoulinHelped.Proof.LinkPureAll
noncomputable section
namespace MoulinHelped.ByteMove.YMates
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Linking MoulinHelped.Linking.Keep
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ : Mach G}

theorem made_of_first {z : ℕ × SessionId G × Link G} (F : Firm k g s σ) (hz : z ∈ σ.2.firsts) :
    stat z.2.2 ∈ origins s ∧ Made k s σ (stat z.2.2) := by
  obtain ⟨-, -, ⟨r, -, R⟩, -⟩ := F.firsts.1 z hz
  exact ⟨R.origin, (F.made _ R.origin).1⟩

theorem mem_all {l : Link G} (M : Made k s σ (stat l)) : l.party ∈ l.task.partyList ++ l.task.receiverList := by
  have := M.seat; simp only [stat, Finset.mem_sdiff, Finset.mem_union] at this
  rcases this.1 with a | a
  exacts [List.mem_append_left _ (mem_olds.2 a), List.mem_append_right _ (mem_news.2 a)]

theorem first_base {z : ℕ × SessionId G × Link G} (F : Firm k g s σ) (hz : z ∈ σ.2.firsts) :
    ∃ nb f, Chain g s σ z.2.2.task z.2.2.parts nb z.2.2.sid z.2.2.sid 0 0 0 [] ∧ nb = (z.2.2.task.partyList ++ z.2.2.task.receiverList).map f ∧
      ∃ o ∈ origins s, o.nonce = f z.2.2.party ∧ o.first = z.1 := by
  obtain ⟨e1, -, ⟨r, -, R⟩, -⟩ := F.firsts.1 z hz
  obtain ⟨nb, y, h⟩ := R.chain
  have own := R.own
  have mem := mem_all (F.made _ R.origin).1
  generalize e0 : (1 : ℕ) = n at h
  generalize et : (0 : ℕ) = tr at h
  generalize es : (0 : ℕ) = st at h
  generalize ep : [r] = past at h
  generalize z.2.2.task = t at h mem ⊢
  cases h with
  | base a b => exact absurd e0 (by decide)
  | pass => omega
  | wave ts msg a b c d f u => omega
  | @view _ y y' n tr st past _ i live taken cs common nonces a b c d =>
    obtain rfl : n = 0 := by omega
    obtain ⟨rfl, rfl⟩ := List.cons.inj ep
    subst et es
    obtain rfl := c.plain
    rw [if_pos rfl] at d
    obtain ⟨hnb, hj⟩ := d
    have hN := hj z.2.2.party
    rw [if_pos mem] at hN
    generalize e3 : (0 : ℕ) = n3 at a
    generalize e4 : ([] : List (Broadcast G)) = p4 at a
    cases a with
    | base a1 a2 a3 =>
      refine ⟨nb, _, .base a1 a2 a3, hnb, ?_⟩
      have hv : nonces z.2.2.party = .inl z.2.2.first := own
      rcases hN with ⟨-, o, ho, -, hon, hof⟩ | ⟨hv', -⟩
      · refine ⟨o, ho, hon, ?_⟩
        rw [hv] at hof
        exact (Sum.inl.inj hof).symm.trans e1
      · rw [hv] at hv'; cases hv'
    | wave _ _ _ _ _ _ _ _ => simp at e4
    | view _ _ _ _ _ _ _ _ _ _ => omega

theorem first_unique (ok : k.Ok) (F : Firm k g s σ) (ne : ¬ Excused σ) {z z' : ℕ × SessionId G × Link G} (hz : z ∈ σ.2.firsts)
    (hz' : z' ∈ σ.2.firsts) (seat : z.2.2.party = z'.2.2.party) (rid : z.2.2.sid = z'.2.2.sid) : z = z' := by
  obtain ⟨nb, f, c, hnb, o, ho, hon, hof⟩ := first_base F hz
  obtain ⟨nb', f', c', hnb', o', ho', hon', hof'⟩ := first_base F hz'
  have M := (made_of_first F hz).2
  rw [rid] at c
  obtain ⟨et, -, enb, -⟩ := chainInj G k g s σ ok F ne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => by omega) (fun _ => by omega) c c'
  have ef : f z.2.2.party = f' z'.2.2.party := by
    have et' : z.2.2.task = z'.2.2.task := et
    rw [hnb, hnb', ← et'] at enb
    rw [← seat]
    exact List.map_inj_left.1 enb _ (mem_all M)
  have first : o.first = o'.first := by
    by_contra hne
    have u := (F.made o ho).2 o' ho'
    rw [if_neg hne] at u
    exact u.1 (hon.trans (ef.trans hon'.symm))
  exact F.firsts.2 z hz z' hz' (hof.symm.trans (first.trans hof'))

theorem mates_pairs (ok : k.Ok) (F : Firm k g s σ) (ne : ¬ Excused σ) {x y : Party G × Bytes × KeyInfo × (Party G → ℕ)}
    (hx : x ∈ s.stored) (hy : y ∈ s.stored) (m : ByteMove.SameKey x y) : (sh σ).pairs[x.2.2.2 y.1]? = (sh σ).pairs[y.2.2.2 x.1]? := by
  obtain ⟨lx, dx, sx, dgx, agx, seatx, namex, keysx, nx⟩ := (F.recs x hx).1
  obtain ⟨ly, dy, sy, dgy, -, seaty, namey, keysy, ny⟩ := (F.recs y hy).1
  have Mx := sx.here F
  have My := sy.here F
  obtain ⟨zy, hzy, -, zystat, zyrid, zykeys, -⟩ := sy
  have kx := dgx.1 ▸ Pure.numbers_plain nx
  have ky := dgy.1 ▸ Pure.numbers_plain ny
  obtain ⟨-, -, nbx, cx⟩ := dgx
  obtain ⟨-, -, nby, cy⟩ := dgy
  rw [namex, m.2.2.2, ← namey] at cx
  obtain ⟨et, -, -, erid, -⟩ := chainInj G k g s σ ok F ne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (absurd kx) (absurd ky) cx cy
  have ySeat : y.1 ∈ ly.task.partyList ++ ly.task.receiverList := seaty ▸ Pure.mem_all.2 (mem_sdiff.1 My.2).1
  have mem : y.1 ∈ others lx := by
    refine (mem_others_iff Mx.1).2 ⟨fun e => m.2.2.1 (seatx ▸ e.symm ▸ rfl), ?_⟩
    rw [et]
    rcases List.mem_append.1 ySeat with a | a
    exacts [.inl (mem_olds.1 a), .inr (mem_news.1 a)]
  obtain ⟨z, hz, zseat, zrid, zpair⟩ := agx y.1 mem m.2.1
  have zyseat : zy.2.2.party = y.1 := (congrArg Link.party zystat).trans seaty
  obtain rfl := first_unique ok F ne hz hzy (zseat.trans zyseat.symm) (zrid.trans (erid.trans zyrid.symm))
  unfold pairOf at zpair
  rw [← keysx, ← keysy, ← zykeys, ← seatx]
  exact zpair
end MoulinHelped.ByteMove.YMates
