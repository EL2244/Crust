SECTIONS { . = 0x08000000; .text : { *(.text*) *(.rodata*) } . = 0x20000000; .bss : { *(.data*) *(.bss*) *(COMMON) } /DISCARD/ : { *(.ARM.exidx*) } }
