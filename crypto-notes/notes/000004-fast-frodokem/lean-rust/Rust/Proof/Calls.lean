import Rust.Spec.Calls

/-! Steps that meet their contracts give `Contracts`. -/

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

theorem contracts_of_calls [Unspecified] [Outside] {step : Contract → Memory → Memory → Prop} (calls : Calls step)
    (sound : ∀ c m m', step c m m' → c.requires m → c.ensures m m') : Contracts := by
  constructor
  · intro x table h
    obtain ⟨_, _, m, m', _, s, e, hx, htable, hx'⟩ := calls.sample x table h
    have := sound _ _ _ s
    simp only [Verus.sample, hx, htable, hx'] at this
    rw [e, WP.spec_ok]; exact this h
  · intro form out st rk stream scratch n blocks rate hc h
    obtain ⟨_, _, _, _, _, m, m', _, _, _, s, e, hout, hst, hrk, hstream, hscratch, hout', hstream', hscratch'⟩ := calls.aes_as form out st rk stream scratch n blocks rate hc h
    have := sound _ _ _ s
    simp only [aes_as, hout, hst, hrk, hstream, hscratch, hout', hstream', hscratch'] at this
    rw [e, WP.spec_ok]; exact this h
  · intro form out s rk stream scratch n blocks rate hc h
    obtain ⟨_, _, _, _, _, m, m', _, _, _, s, e, hout, hs, hrk, hstream, hscratch, hout', hstream', hscratch'⟩ := calls.aes_sa form out s rk stream scratch n blocks rate hc h
    have := sound _ _ _ s
    simp only [aes_sa, hout, hs, hrk, hstream, hscratch, hout', hstream', hscratch'] at this
    rw [e, WP.spec_ok]; exact this h
  · intro runs states input out blocks rate_in rate_out hc h
    obtain ⟨_, _, _, m, m', _, _, s, e, hstates, hinput, hout, hstates', hout'⟩ := calls.sponge2 runs states input out blocks rate_in rate_out hc h
    have := sound _ _ _ s
    simp only [sponge2, hstates, hinput, hout, hstates', hout'] at this
    rw [e, WP.spec_ok]; exact this h
  · intro form out seed first blocks stride hc h
    obtain ⟨_, _, m, m', _, s, e, hout, hseed, hout'⟩ := calls.shake_rows form out seed first blocks stride hc h
    have := sound _ _ _ s
    simp only [shake_rows, hout, hseed, hout'] at this
    rw [e, WP.spec_ok]; exact this h
  · intro form out st rows n stride count hc h
    obtain ⟨_, _, _, m, m', _, s, e, hout, hst, hrows, hout'⟩ := calls.rows_as form out st rows n stride count hc h
    have := sound _ _ _ s
    simp only [rows_as, hout, hst, hrows, hout'] at this
    rw [e, WP.spec_ok]; exact this h
  · intro form out s first rows n stride hc h
    obtain ⟨_, _, _, m, m', _, s, e, hout, hs, hrows, hout'⟩ := calls.rows_sa form out s first rows n stride hc h
    have := sound _ _ _ s
    simp only [rows_sa, hout, hs, hrows, hout'] at this
    rw [e, WP.spec_ok]; exact this h
  · intro layout table s rk n by_column hc h
    obtain ⟨_, _, _, m, m', _, s, e, htable, hs, hrk, htable'⟩ := calls.prepare layout table s rk n by_column hc h
    have := sound _ _ _ s
    simp only [prepare, htable, hs, hrk, htable'] at this
    rw [e, WP.spec_ok]; exact this h
  · intro layout out table rk n first states g hc h
    obtain ⟨_, _, _, _, m, m', _, _, _, s, e, hout, htable, hrk, hstates, hout', htable', hstates'⟩ := calls.sa_tile layout out table rk n first states g hc h
    have := sound _ _ _ s
    simp only [sa_tile, hout, htable, hrk, hstates, hout', htable', hstates'] at this
    rw [e, WP.spec_ok]; exact this h
  · intro layout out table rk n first states g hc h
    obtain ⟨_, _, _, _, m, m', _, _, s, e, hout, htable, hrk, hstates, hout', hstates'⟩ := calls.as_tile layout out table rk n first states g hc h
    have := sound _ _ _ s
    simp only [as_tile, hout, htable, hrk, hstates, hout', hstates'] at this
    rw [e, WP.spec_ok]; exact this h
  · intro layout out rows stride table n g hc h
    obtain ⟨_, _, _, m, m', _, s, e, hout, hrows, htable, hout'⟩ := calls.table_rows_as layout out rows stride table n g hc h
    have := sound _ _ _ s
    simp only [table_rows_as, hout, hrows, htable, hout'] at this
    rw [e, WP.spec_ok]; exact this h
  · intro layout out rows stride table first n count g hc h
    obtain ⟨_, _, _, m, m', _, s, e, hout, hrows, htable, hout'⟩ := calls.table_rows_sa layout out rows stride table first n count g hc h
    have := sound _ _ _ s
    simp only [table_rows_sa, hout, hrows, htable, hout'] at this
    rw [e, WP.spec_ok]; exact this h
  · intro form out stride states blocks hc h
    obtain ⟨_, _, m, m', _, s, e, hout, hstates, hout'⟩ := calls.squeeze_rows form out stride states blocks hc h
    have := sound _ _ _ s
    simp only [squeeze_rows, hout, hstates, hout'] at this
    rw [e, WP.spec_ok]; exact this h
  · intro kc a hc h
    obtain ⟨_, m, m', _, s, e, ha, ha'⟩ := calls.kernel_permute kc a hc h
    have := sound _ _ _ s
    simp only [kernel_permute, ha, ha'] at this
    rw [e, WP.spec_ok]; exact this h
  · intro kc a hc h
    obtain ⟨_, m, m', _, s, e, ha, ha'⟩ := calls.kernel_permute_pair kc a hc h
    have := sound _ _ _ s
    simp only [kernel_permute_pair, ha, ha'] at this
    rw [e, WP.spec_ok]; exact this h

end FrodoAsm.Verus.Kem
