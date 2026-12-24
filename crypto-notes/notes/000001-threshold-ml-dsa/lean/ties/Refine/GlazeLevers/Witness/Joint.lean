import Refine.GlazeLevers.Main
import Refine.GlazeLevers.Witness.Session
import Refine.GlazeSamples.Witness.Load
import Refine.MoulinUnaided.Witness.Engine
/-! # Premises on sessions are met together, on idle values -/
noncomputable section
namespace Refine.GlazeLevers.Joint
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical Finset
open GlazeLasting (ZQ need Write)
open GlazeSamples (Loaded IsLoaded hashed)

/-- At each stage a session, a loaded store of its party that admits it and a reply with the fields of each step stand together. All values are idle. -/
theorem came [Ext] (w : Glaze.Words64) {fresh} (hf : glaze_lasting.ext.Load.fresh = .ok fresh) (p : session.Plan) (fits : (planOf p).Fits) (k : U8) (m : session.Step) :
    ∃ s σ L l Y y, SessionIs s σ ∧ σ.stage = k.val ∧ IsLoaded L l ∧ σ.On l ∧ σ.admitted l = .ok () ∧
      MoulinUnaided.Wire.Came Y y σ.size 0 (σ.plan.fields (moveOf m)) := by
  obtain ⟨⟨_, _⟩, -⟩ := GlazeLasting.Main.field; skip
  obtain ⟨s, σ, hs, e0, e1, e2, e3, e4⟩ := Session.session_at p fits k
  obtain ⟨_, μ, b, marks, L, l, -, -, hL, -⟩ := GlazeSamples.Load.met w hf
  have c := hL.store.fine.counts
  have sz : σ.size = 2 := by simp [Sess.size, e1]
  let ps : moulin_mpc.parties.Parties := ⟨.Batch, .from [1#u8, 2#u8] (by simp; scalar_tac), 0#usize⟩
  have hp : MoulinUnaided.Wire.PartiesAre ps (MoulinUnaided.Wire.partiesOf ps) := ⟨rfl, by simp [MoulinUnaided.Wire.Parties.Fine, MoulinUnaided.Wire.partiesOf, ps, nats]⟩
  have two : (MoulinUnaided.Wire.partiesOf ps).signers.length = 2 := by simp [MoulinUnaided.Wire.partiesOf, ps, nats]
  obtain ⟨v, -, hv⟩ := spec_imp_exists ((Main.planned.1 w).fields m p (MoulinUnaided.Wire.partiesOf ps))
  obtain ⟨Y, y, hY⟩ := MoulinUnaided.Engine.reply (by unfold MoulinUnaided.Wire.Wide; exact w.max) hp hv
  let l' : Loaded := { l with store := { l.store with party := 0 }, marks := 0, owed := false, load := 0 }
  refine ⟨s, σ, { L with store := { L.store with party := 0#usize }, marks := 0#u32, owed := false, load := ⟨0⟩ }, l', Y, y, hs, e4,
    ⟨⟨⟨⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, by show 0 < l.store.n; omega⟩, hL.store.fine.share, hL.store.fine.own, hL.store.fine.partners, hL.store.fine.parts⟩,
      hL.store.form, hL.store.strings, ⟨rfl, hL.store.numbers.2⟩, hL.store.share, hL.store.own, hL.store.provers, hL.store.verifiers⟩, hL.hat, ⟨rfl, rfl⟩, hL.keys, rfl⟩,
    fun _ => by simp [GlazeLasting.Pairs.party, e1, e2, l'], GlazeSamples.Load.admits_ok.2 ⟨e3, by simp [l'], fun j m => ⟨?_, by simp [l']⟩⟩, by rw [sz, e0]; rw [two] at hY; exact hY⟩
  rw [e1] at m; show j < l.store.n; simp at m; omega
theorem zero_accept (σ : Sess) (L : Loaded) (a : σ.admitted L = .ok ()) (t : GlazeSamples.Check.Tested) (h1 : t.sums = .replicate 5 0) (h2 : t.due = .replicate 5 0)
    (h3 : t.failed = false) : Check.accept σ L t = .ok () := by
  simp [Check.accept, Sess.passed, a, need, h1, h2, h3, List.replicate] <;> rfl
/-- An idle call passes test, write and accept: sums and values 0, and the hash that the verifier forms itself. -/
theorem idle (σ : Sess) (L : Loaded) (a : σ.admitted L = .ok ()) (two : σ.partners.length = 1) : ∃ (r : GlazeSamples.Check.Read) (t : GlazeSamples.Check.Tested) (w : Write) (L' : Loaded),
    r.call.due = .replicate 5 0 ∧ Check.test σ L r [false] = .ok (t, w, L') ∧ (L'.written w).1 = .ok () ∧ Check.accept σ (L'.written w).2 t = .ok () := by
  let c : GlazeSamples.Check.Call := ⟨[], .replicate 5 0, .replicate 5 (.replicate 8192 0), .replicate 5 0, .replicate 5 0, .replicate 10 0⟩
  let j := σ.partners[0]!; let p := L.partner j
  let hsh := hashed c.cx j σ.pairs.party [] ((c.sums ((c.keys.drop (10 * 0)).take 10) σ.weights[σ.others[0]!]! p.keys.joined).mapIdx fun l x => x - p.digit * (List.replicate 5 (0 : ZQ))[l]!)
  let r : GlazeSamples.Check.Read := ⟨c, [(.replicate 5 0, [], hsh)]⟩
  have nf : ¬ Check.Fails σ L r 0 := fun h => h rfl
  have mk : (L.mark σ.partners [false]).2.marks = L.marks := by
    obtain ⟨x, e⟩ := List.length_eq_one_iff.1 two
    simp [GlazeSamples.Loaded.mark, e]
  refine ⟨r, _, _, _, rfl, by simp only [Check.test, a, need, two]; simp [nf]; first | rfl | exact ⟨rfl, rfl⟩, ?_, ?_⟩
  · simp [GlazeSamples.Loaded.written, GlazeSamples.Loaded.mark]
  · have ad : σ.admitted ((L.mark σ.partners [false]).2.written (L.mark σ.partners [false]).1).2 = .ok () := by
      obtain ⟨e, -, s⟩ := GlazeSamples.Load.admits_ok.1 a
      have wr : ((L.mark σ.partners [false]).2.written (L.mark σ.partners [false]).1).2 = { (L.mark σ.partners [false]).2 with owed := false } := by
        simp [GlazeSamples.Loaded.written, GlazeSamples.Loaded.mark]
      rw [wr]
      exact GlazeSamples.Load.admits_ok.2 ⟨e, by simp, fun j m => ⟨(s j m).1, by simp only [mk]; exact (s j m).2⟩⟩
    exact zero_accept σ _ ad _ (by simp [r, c, List.replicate]) (by simp [r, c]) (by simp [nf])

end Refine.GlazeLevers.Joint
