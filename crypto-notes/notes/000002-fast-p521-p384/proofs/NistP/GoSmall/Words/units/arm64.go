// Written by driver.py. Do not edit.

package fastp

func units_p384m(z, x *words) { *z = p384m.inverseByUnits(x, false) }
func unitsPublic_p384m(z, x *words) { *z = p384m.inverseByUnits(x, true) }
func units_n384m(z, x *words) { *z = n384m.inverseByUnits(x, false) }
func unitsPublic_n384m(z, x *words) { *z = n384m.inverseByUnits(x, true) }
func units_p521m(z, x *words) { *z = p521m.inverseByUnits(x, false) }
func unitsPublic_p521m(z, x *words) { *z = p521m.inverseByUnits(x, true) }
func units_n521m(z, x *words) { *z = n521m.inverseByUnits(x, false) }
func unitsPublic_n521m(z, x *words) { *z = n521m.inverseByUnits(x, true) }
